// Written by Claude Opus 5.5
// hexminmax.cpp -- search for hexomino orders whose largest fence is as small as possible.
//
//   g++ -O3 -march=native -std=c++20 -pthread -o hexminmax hexminmax.cpp
//   ./hexminmax [threads=all] [seconds=1800] [seed=random]
//
// Every thread runs simulated annealing chains (20000 moves, T: 2.0 -> 0.2), each started from a
// uniformly random order.  The value of an order is the exact fixed-order fence DP of the paper
// (state = position + orientation of the attachment edge, all pairs of attachment edges).
// Speed-ups:
//  * transitions restricted to reference vectors with rotation D in {0, +90 deg} and |v|_1 >= 3,
//  * lazy acceptance: draw the threshold first; a beam-pruned DP gives a valid LOWER bound and
//    rejects most candidates in ~1 ms; survivors get the exact DP pruned by the circle bound,
//  * plateau tie-break: number of optimal DP paths,
//  * every new record is re-evaluated with the full repertoire before it is printed.
// Output: one line per finished chain and one line per new global record (1-based piece ids,
// ids/shapes as in hexomino-orders.jl).
#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <thread>
#include <tuple>
#include <vector>

using Cell = std::pair<int, int>;
constexpr int NP = 35;
static const std::vector<std::vector<Cell>> SHAPES = {
    {{0,0},{0,1},{0,2},{0,3},{0,4},{0,5}}, {{0,0},{0,1},{0,2},{0,3},{0,4},{1,0}}, {{0,0},{0,1},{0,2},{0,3},{0,4},{1,1}},
    {{0,0},{0,1},{0,2},{0,3},{0,4},{1,2}}, {{0,0},{0,1},{0,2},{0,3},{1,0},{1,1}}, {{0,0},{0,1},{0,2},{0,3},{1,0},{1,2}},
    {{0,0},{0,1},{0,2},{0,3},{1,0},{1,3}}, {{0,0},{0,1},{0,2},{0,3},{1,0},{2,0}}, {{0,0},{0,1},{0,2},{0,3},{1,1},{1,2}},
    {{0,0},{0,1},{0,2},{0,3},{1,1},{2,1}}, {{0,0},{0,1},{0,2},{0,3},{1,3},{1,4}}, {{0,0},{0,1},{0,2},{1,0},{1,1},{1,2}},
    {{0,0},{0,1},{0,2},{1,0},{1,1},{2,0}}, {{0,0},{0,1},{0,2},{1,0},{1,1},{2,1}}, {{0,0},{0,1},{0,2},{1,0},{1,2},{1,3}},
    {{0,0},{0,1},{0,2},{1,0},{1,2},{2,0}}, {{0,0},{0,1},{0,2},{1,1},{1,2},{1,3}}, {{0,0},{0,1},{0,2},{1,1},{2,0},{2,1}},
    {{0,0},{0,1},{0,2},{1,1},{2,1},{3,1}}, {{0,0},{0,1},{0,2},{1,2},{1,3},{1,4}}, {{0,0},{0,1},{0,2},{1,2},{1,3},{2,2}},
    {{0,0},{0,1},{0,2},{1,2},{1,3},{2,3}}, {{0,0},{0,1},{0,2},{1,2},{2,2},{2,3}}, {{0,0},{0,1},{1,0},{1,1},{1,2},{2,1}},
    {{0,0},{0,1},{1,0},{1,1},{1,2},{2,2}}, {{0,0},{0,1},{1,1},{1,2},{1,3},{2,1}}, {{0,0},{0,1},{1,1},{1,2},{1,3},{2,2}},
    {{0,0},{0,1},{1,1},{1,2},{1,3},{2,3}}, {{0,0},{0,1},{1,1},{1,2},{2,0},{2,1}}, {{0,0},{0,1},{1,1},{1,2},{2,1},{3,1}},
    {{0,0},{0,1},{1,1},{1,2},{2,2},{2,3}}, {{0,0},{0,1},{1,1},{2,1},{2,2},{3,1}}, {{0,0},{0,1},{1,1},{2,1},{3,1},{3,2}},
    {{0,1},{1,0},{1,1},{1,2},{1,3},{2,1}}, {{0,1},{1,0},{1,1},{1,2},{1,3},{2,2}}};

// ---------------------------------------------------------------- repertoire
// A transition: piece entered through an attachment edge with orientation o (0..3) leaves through
// one with orientation `no`, the inner endpoint moves by (dx,dy) cells, a8 = 8 * own Shoelace area.
struct Trans { int8_t no, dx, dy; int32_t a8; };
struct Table { std::vector<Trans> t[NP][4]; int maxL1[NP]; double maxLen[NP], maxDelta[NP]; };
struct Raw { int o, no, dx, dy, a8, D; };

static std::vector<Cell> normalize(std::vector<Cell> P) {
  int mx = INT_MAX, my = INT_MAX;
  for (auto& [x, y] : P) mx = std::min(mx, x), my = std::min(my, y);
  for (auto& [x, y] : P) x -= mx, y -= my;
  std::sort(P.begin(), P.end());
  return P;
}
static int dir_index(int dx, int dy) { return dy == -2 ? 0 : dx == 2 ? 1 : dy == 2 ? 2 : 3; }  // S,E,N,W (ccw)

static std::vector<Raw> raw_transitions(int p) {
  std::vector<Raw> out;
  std::vector<std::vector<Cell>> orients;
  for (int f = 0; f < 2; f++)
    for (int r = 0; r < 4; r++) {
      std::vector<Cell> Q;
      for (auto [x, y] : SHAPES[p]) {
        if (f) std::swap(x, y);
        for (int k = 0; k < r; k++) { int t = x; x = -y; y = t; }
        Q.push_back({x, y});
      }
      Q = normalize(Q);
      if (std::find(orients.begin(), orients.end(), Q) == orients.end()) orients.push_back(Q);
    }
  static const int DIRS[4][2] = {{0, -1}, {1, 0}, {0, 1}, {-1, 0}};
  for (auto& tiles : orients) {
    std::set<Cell> S(tiles.begin(), tiles.end());
    std::map<Cell, Cell> succ;  // clockwise boundary in doubled coordinates
    for (auto [x, y] : tiles)
      for (auto& d : DIRS)
        if (!S.count({x + d[0], y + d[1]})) {
          int mx = 2 * x + d[0], my = 2 * y + d[1];
          succ[{mx - d[1], my + d[0]}] = {mx + d[1], my - d[0]};
        }
    std::vector<Cell> path{succ.begin()->first};
    for (Cell c = succ[path[0]]; c != path[0]; c = succ[c]) path.push_back(c);
    int L = path.size();
    std::vector<Cell> w(path);
    w.insert(w.end(), path.begin(), path.end());
    w.push_back(path[0]);
    auto edir = [&](int k) { return dir_index(w[k + 1].first - w[k].first, w[k + 1].second - w[k].second); };
    for (int s = 0; s < L; s++)
      for (int e = s + 1; e < s + L; e++) {
        Cell o = w[s + 1];
        int a8 = 0, turn = 0;
        for (int k = s + 1; k < e; k++)
          a8 += (w[k].first - o.first) * (w[k + 1].second - o.second) - (w[k + 1].first - o.first) * (w[k].second - o.second);
        for (int k = s; k < e; k++) { int t = ((edir(k + 1) - edir(k)) % 4 + 4) % 4; turn += t == 1 ? 1 : t == 3 ? -1 : 0; }
        int no = dir_index(w[e].first - w[e + 1].first, w[e].second - w[e + 1].second);
        out.push_back({edir(s), no, (w[e].first - o.first) / 2, (w[e].second - o.second) / 2, a8, turn + 2});
      }
  }
  return out;
}

template <class Keep>
static Table make_table(Keep keep) {
  Table T;
  for (int p = 0; p < NP; p++) {
    std::map<std::tuple<int, int, int, int>, int> best;  // (o,no,dx,dy) -> max a8
    for (const Raw& r : raw_transitions(p))
      if (keep(r)) {
        auto k = std::make_tuple(r.o, r.no, r.dx, r.dy);
        auto it = best.find(k);
        if (it == best.end() || r.a8 > it->second) best[k] = r.a8;
      }
    T.maxL1[p] = 0; T.maxLen[p] = 0; T.maxDelta[p] = -1e9;
    for (auto& [k, a] : best) {
      auto [o, no, dx, dy] = k;
      T.t[p][o].push_back({(int8_t)no, (int8_t)dx, (int8_t)dy, a});
      T.maxL1[p] = std::max(T.maxL1[p], std::abs(dx) + std::abs(dy));
      T.maxLen[p] = std::max(T.maxLen[p], std::hypot((double)dx, (double)dy));
      T.maxDelta[p] = std::max(T.maxDelta[p], a / 8.0);
    }
  }
  return T;
}

// max area enclosed by a chord of length c and a curve of length L: L^2 * f(c/L) (circular arc)
struct Seg {
  static constexpr int N = 4096;
  double f[N + 1];
  Seg() {
    f[0] = 1 / (4 * M_PI); f[N] = 0;
    for (int k = 1; k < N; k++) {
      double r = (double)k / N, lo = 1e-12, hi = M_PI;
      for (int it = 0; it < 100; it++) { double m = (lo + hi) / 2; (std::sin(m) / m > r ? lo : hi) = m; }
      double th = (lo + hi) / 2;
      f[k] = (2 * th - std::sin(2 * th)) / (8 * th * th);
    }
  }
  double ub(double c, double L) const {  // upper bound (grid point below)
    if (c > L + 1e-9) return -1e18;
    return L * L * f[std::min(N, (int)(c / std::max(L, 1e-9) * N))];
  }
} SEG;

// ---------------------------------------------------------------- fixed-order DP
// target > 0 : drop states whose circle upper bound < target (exact if result >= target)
// beam  > 0  : drop states whose potential is more than `beam` below the step's best (lower bound)
// count      : if non-null, receives the number of optimal DP paths
struct DP {
  static constexpr int R = 128, S = 2 * R + 1, SS = S * S;
  std::vector<int32_t> A, B, actA, actB;
  std::vector<double> CA, CB, pot;
  DP() : A(4 * SS, INT_MIN), B(4 * SS, INT_MIN), CA(4 * SS, 0), CB(4 * SS, 0) {}
  static int idx(int o, int x, int y) { return (o * S + x + R) * S + y + R; }

  int run(const Table& T, const std::vector<int>& ord, double target = 0, double beam = 0, double* count = nullptr) {
    int n = ord.size();
    std::vector<int> suf(n + 1, 0);
    std::vector<double> sufL(n + 1, 0), sufD(n + 1, 0);
    for (int i = n - 1; i >= 0; i--) {
      suf[i] = suf[i + 1] + T.maxL1[ord[i]];
      sufL[i] = sufL[i + 1] + T.maxLen[ord[i]];
      sufD[i] = sufD[i + 1] + T.maxDelta[ord[i]];
    }
    const int start = idx(2, 0, 0);  // origin, attachment edge pointing north
    actA.assign(1, start); A[start] = 0; CA[start] = 1;
    for (int i = 0; i < n; i++) {
      bool last = i == n - 1;
      actB.clear();
      for (int id : actA) {
        int32_t a = A[id]; double c = CA[id];
        A[id] = INT_MIN;
        int o = id / SS, x = id % SS / S - R, y = id % S - R;
        for (const Trans& t : T.t[ord[i]][o]) {
          int nx = x + t.dx, ny = y + t.dy;
          if (std::abs(nx) + std::abs(ny) > suf[i + 1] || (last && t.no != 2)) continue;
          int32_t na = a + t.a8 + 4 * (x * t.dy - y * t.dx);
          int nid = idx(t.no, nx, ny);
          if (B[nid] == INT_MIN) { B[nid] = na; CB[nid] = c; actB.push_back(nid); }
          else if (na > B[nid]) { B[nid] = na; CB[nid] = c; }
          else if (na == B[nid]) CB[nid] += c;
        }
      }
      if ((target > 0 || beam > 0) && !last) {
        pot.resize(actB.size());
        double best = -1e18;
        for (size_t k = 0; k < actB.size(); k++) {
          int id = actB[k], x = id % SS / S - R, y = id % S - R;
          pot[k] = B[id] / 8.0 + SEG.ub(std::sqrt(double(x * x + y * y)), sufL[i + 1]) + sufD[i + 1];
          best = std::max(best, pot[k]);
        }
        double thr = std::max(target > 0 ? target - 1e-6 : -1e18, beam > 0 ? best - beam : -1e18);
        size_t w = 0;
        for (size_t k = 0; k < actB.size(); k++)
          if (pot[k] >= thr) actB[w++] = actB[k]; else B[actB[k]] = INT_MIN;
        actB.resize(w);
      }
      std::swap(A, B); std::swap(CA, CB); std::swap(actA, actB);
    }
    int32_t best = INT_MIN; double cnt = 0;
    for (int id : actA) {
      if (A[id] > best) best = A[id], cnt = CA[id]; else if (A[id] == best) cnt += CA[id];
      A[id] = INT_MIN;
    }
    if (count) *count = cnt;
    return best == INT_MIN ? -1 : best / 8;
  }
};

// ---------------------------------------------------------------- annealing
int main(int argc, char** argv) {
  int nth = argc > 1 ? atoi(argv[1]) : (int)std::thread::hardware_concurrency();
  double secs = argc > 2 ? atof(argv[2]) : 1800;
  unsigned long long seed = argc > 3 ? strtoull(argv[3], 0, 10) : std::random_device{}();
  const Table FULL = make_table([](const Raw&) { return true; });
  const Table RED = make_table([](const Raw& r) { return (r.D == 0 || r.D == 1) && std::abs(r.dx) + std::abs(r.dy) >= 3; });
  const long long CHAIN = 20000;
  const double T0 = 2.0, T1 = 0.2, LAMBDA = 0.06;

  std::mutex mtx;
  int gbest = INT_MAX;
  auto t0 = std::chrono::steady_clock::now();
  auto elapsed = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  auto print = [&](const char* what, int v, const std::vector<int>& o) {
    printf("[%6.0fs] %s %d :", elapsed(), what, v);
    for (int i = 0; i < NP; i++) printf("%s%d", i ? "," : " ", o[i] + 1);
    printf("\n");
    fflush(stdout);
  };
  std::vector<std::thread> th;
  for (int t = 0; t < nth; t++)
    th.emplace_back([&, t] {
      std::mt19937_64 rng(seed * 1000003ull + t);
      std::uniform_real_distribution<double> U(0, 1);
      DP dp;
      auto obj = [&](int v, double c) { return v + std::min(0.9, LAMBDA * std::log(std::max(1.0, c))); };
      while (elapsed() < secs) {
        std::vector<int> cur(NP);
        for (int i = 0; i < NP; i++) cur[i] = i;
        std::shuffle(cur.begin(), cur.end(), rng);
        double c;
        int v = dp.run(RED, cur, 0, 0, &c);
        double cv = obj(v, c);
        int chain_best = v;
        std::vector<int> chain_order = cur;
        for (long long it = 0; it < CHAIN && elapsed() < secs; it++) {
          double thr = cv + T0 * std::pow(T1 / T0, double(it) / CHAIN) * -std::log(1 - U(rng));
          auto cand = cur;
          for (int m = 0, nm = 1 + (U(rng) < 0.3); m < nm; m++) {
            int i = rng() % NP, j = rng() % NP, r = rng() % 100;
            while (j == i) j = rng() % NP;
            if (r < 45) std::swap(cand[i], cand[j]);
            else if (r < 80) { int x = cand[i]; cand.erase(cand.begin() + i); cand.insert(cand.begin() + j, x); }
            else std::reverse(cand.begin() + std::min(i, j), cand.begin() + std::max(i, j) + 1);
          }
          int lb = dp.run(RED, cand, 0, 40);  // valid lower bound on the maximum
          if (lb >= thr) continue;
          int nv = dp.run(RED, cand, std::max(lb, 0), 0, &c);  // exact (target <= true max)
          if (nv < 0) nv = dp.run(RED, cand, 0, 0, &c);
          if (obj(nv, c) >= thr) continue;
          cur = cand; cv = obj(nv, c);
          if (nv < chain_best) { chain_best = nv; chain_order = cand; }
        }
        int vf = dp.run(FULL, chain_order);  // confirm with all pairs of attachment edges
        std::lock_guard<std::mutex> lk(mtx);
        print("chain end", vf, chain_order);
        if (vf < gbest) { gbest = vf; print("NEW BEST", vf, chain_order); }
      }
    });
  for (auto& x : th) x.join();
  printf("best %d\n", gbest);
}
