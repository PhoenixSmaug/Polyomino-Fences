// multisets n T reference.txt out.txt width budget [mu8]
//
// STEP 1 of the upper bound (paper, Sections 2-4). Lists every multiset M of vector classes that belongs to a selection of one option per
// free n-omino with  sum D = 4,  sum B even  and  F(M) + sum Delta >= T.   All decisions use integers.
//
// Units.  Coordinates are doubled, so midpoints of edges are integral. For doubled classes (a,c), a >= c >= 0:
//     64 F(M) = sum_{v,w in M} phi(v,w),   phi((a,c),(a',c')) = max(a(a'+c'), (a+c)a')
//     g(v) = sum_{w in L} phi(v,w),  H = sum_{w in L} g(w),  G = sum_{v in M} g(v),  d = 8 Delta (an integer).
// Lemma "linear bound" reads  64 F(M) H <= G^2 <= (l+u) G - l u  for l <= G <= u. Therefore F(M) + sum Delta >= T implies
//     sum_i score(o_i) + 32 H mu8 - l u >= 64 H T,      score(o) = (l+u) g(v) + 8 H (d - mu8 D),      mu = mu8/8.          (*)
// One cell corresponds to 64 H. The PRICE of an option is (best score of the piece) - (its score) >= 0; the BUDGET is (left side of (*) with
// the best option for every piece) - 64 H T. All prices of a selection together must fit into the budget (Lemma "budget").
//
// reference.txt: the multiset L ("8*sumDelta  a c m  a c m ..."; the first number is ignored). width (cells): size of the core interval,
// budget (cells): bound used for dropping options. L, width, budget and mu8 influence only the speed: every value gives a complete list or an abort.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 Int;                  // scores and bounds
typedef unsigned __int128 Key;         // a polyomino: sorted cells, 8 bits each
typedef pair<int, int> Class;          // (a,c), doubled coordinates
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "REQUIREMENT FAILED: %s (line %d)\n", #x, __LINE__); exit(3); } } while (0)

const int THREADS = 4, MAXA = 34;      // doubled coordinates of vectors are at most 2(n+1) <= 32
const Int NONE = -((Int)1 << 120);
const int DX[4] = {1, 0, -1, 0}, DY[4] = {0, 1, 0, -1};   // directions E, N, W, S; +1 = left turn

int n;
ll g[MAXA][MAXA];
ll phi(ll a, ll c, ll a2, ll c2) { return max(a * (a2 + c2), (a + c) * a2); }

template <class F> void parallel(size_t N, F f) {
  vector<thread> t;
  for (int k = 0; k < THREADS; k++) t.emplace_back([&f, k, N] { f(k, N * k / THREADS, N * (k + 1) / THREADS); });
  for (auto &x : t) x.join();
}

// ---------------------------------------------------------------- free polyominoes: add a cell to every smaller one, keep canonical forms
void unpack(Key k, int m, int *x, int *y) {
  for (int i = 0; i < m; i++, k >>= 8) { x[i] = (int)(k & 255) >> 4; y[i] = (int)(k & 15); }
}
Key canonical(const int *x, const int *y, int m) {        // least key over the 8 symmetries, lower left corner at (0,0)
  Key best = ~(Key)0;
  for (int s = 0; s < 8; s++) {
    int u[16], v[16], mu = 99, mv = 99;
    for (int i = 0; i < m; i++) {
      int p = s & 1 ? -x[i] : x[i], q = s & 2 ? -y[i] : y[i];
      if (s & 4) swap(p, q);
      u[i] = p; v[i] = q; mu = min(mu, p); mv = min(mv, q);
    }
    uint8_t cell[16];
    for (int i = 0; i < m; i++) cell[i] = (uint8_t)((u[i] - mu) << 4 | (v[i] - mv));
    sort(cell, cell + m);
    Key k = 0;
    for (int i = m - 1; i >= 0; i--) k = k << 8 | cell[i];
    best = min(best, k);
  }
  return best;
}
void sort_unique(vector<Key> &v) { sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end()); }
vector<Key> all_polyominoes() {
  vector<Key> P{0};
  for (int m = 1; m < n; m++) {
    vector<Key> part[THREADS];
    parallel(P.size(), [&](int t, size_t from, size_t to) {
      vector<Key> &out = part[t];
      size_t limit = 1 << 20;
      for (size_t i = from; i < to; i++) {
        int x[16], y[16];
        unpack(P[i], m, x, y);
        for (int j = 0; j < m; j++) for (int h = 0; h < 4; h++) {
          x[m] = x[j] + DX[h]; y[m] = y[j] + DY[h];
          bool occupied = false;
          for (int k = 0; k < m; k++) occupied |= x[k] == x[m] && y[k] == y[m];
          if (!occupied) out.push_back(canonical(x, y, m + 1));
        }
        if (out.size() > limit) { sort_unique(out); limit = max<size_t>(1 << 20, 2 * out.size()); }
      }
      sort_unique(out);
    });
    P.clear(); P.shrink_to_fit();
    for (auto &v : part) {
      size_t k = P.size();
      P.insert(P.end(), v.begin(), v.end());
      vector<Key>().swap(v);
      inplace_merge(P.begin(), P.begin() + k, P.end());
      P.erase(unique(P.begin(), P.end()), P.end());
    }
  }
  return P;
}

// ---------------------------------------------------------------- options of a piece (paper, Section 2)
struct Option { int a, c, D, B, d; };                     // class, rotation, parity, d = 8 Delta
bool operator<(const Option &p, const Option &q) { return tie(p.a, p.c, p.D, p.B, p.d) < tie(q.a, q.c, q.D, q.B, q.d); }

// All options, for equal (a,c,D,B) only the one with the largest d; the first one is the null option.
void options(const int *cx, const int *cy, vector<Option> &result) {
  static thread_local bool in[20][20];
  for (int i = 0; i < n; i++) in[cx[i] + 2][cy[i] + 2] = true;
  auto cell = [&](int x, int y) { return in[x + 2][y + 2]; };

  // Outer boundary, clockwise (interior on the right). Edge i starts at (X,Y), has direction dir; turn[i] = turn at its end.
  int X[80], Y[80], dir[80], turn[80], len = 0;
  int r = 0;
  for (int i = 1; i < n; i++) if (cx[i] > cx[r]) r = i;
  int x = cx[r] + 1, y = cy[r] + 1, h = 3;                // right side of a rightmost cell, going south: on the outer boundary
  const int x0 = x, y0 = y, h0 = h;
  do {
    REQUIRE(len < 79);
    X[len] = x; Y[len] = y; dir[len] = h;
    x += DX[h]; y += DY[h];
    int R = (h + 3) & 3, L = (h + 1) & 3;
    auto ahead = [&](int side) { return cell(x + (DX[h] + DX[side] - 1) / 2, y + (DY[h] + DY[side] - 1) / 2); };
    if (!ahead(R)) { turn[len] = -1; h = R; }             // the cell ahead on the right is not in the piece: turn right
    else if (!ahead(L)) turn[len] = 0;
    else { turn[len] = 1; h = L; }
    len++;
  } while (x != x0 || y != y0 || h != h0);
  for (int i = 0; i < n; i++) in[cx[i] + 2][cy[i] + 2] = false;

  static thread_local int16_t best[MAXA][MAXA][32][2];
  static thread_local bool ready = false;
  if (!ready) { fill(&best[0][0][0][0], &best[0][0][0][0] + MAXA * MAXA * 32 * 2, INT16_MIN); ready = true; }
  static thread_local vector<array<int, 4>> used;
  used.clear();
  for (int in_edge = 0; in_edge < len; in_edge++) {
    // The part facing the region runs from the end of in_edge to the start of out_edge. Doubled coordinates relative to the first midpoint.
    const int mx = 2 * X[in_edge] + DX[dir[in_edge]], my = 2 * Y[in_edge] + DY[dir[in_edge]];
    int px = DX[dir[in_edge]], py = DY[dir[in_edge]];     // current boundary point, first the inner end of in_edge
    const int ix = px, iy = py;
    int cross = 0, D = 2, e = in_edge;                    // cross = twice the area swept so far, in doubled coordinates
    for (int k = 1; k < len; k++) {
      D += turn[e];
      e = e + 1 == len ? 0 : e + 1;                       // e is now the outgoing edge; its inner end is (px,py)
      const int vx = 2 * X[e] + DX[dir[e]] - mx, vy = 2 * Y[e] + DY[dir[e]] - my;
      const int d = cross + px * vy - py * vx;            // closed path: midpoint, boundary part, midpoint, back along -v
      int a = abs(vx), c = abs(vy);
      if (a < c) swap(a, c);
      const int B = ((px - ix) / 2 + (py - iy) / 2) & 1;
      REQUIRE(a < MAXA && D > -16 && D < 16 && abs(d) < 30000);
      int16_t &z = best[a][c][D + 16][B];
      if (z == INT16_MIN) used.push_back({a, c, D, B});
      z = max<int16_t>(z, (int16_t)d);
      const int qx = px + 2 * DX[dir[e]], qy = py + 2 * DY[dir[e]];
      cross += px * qy - py * qx;
      px = qx; py = qy;
    }
  }
  result.assign(1, {0, 0, 0, 0, 0});
  for (auto &u : used) {
    int16_t &z = best[u[0]][u[1]][u[2] + 16][u[3]];
    result.push_back({u[0], u[1], u[2], u[3], z});
    z = INT16_MIN;
  }
}

// ----------------------------------------------------------------
struct Type { vector<Option> opt; ll count; };            // pieces with the same options (d relative to the first one)
struct Interval { Int l, u; };

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: multisets n T reference.txt out.txt width budget [mu8]\n"); return 2; }
  n = atoi(argv[1]);
  const ll T = atoll(argv[2]);
  const double width_cells = atof(argv[5]), budget_cells = atof(argv[6]);
  const ll mu8 = argc > 7 ? atoll(argv[7]) : 19;
  REQUIRE(n >= 5 && n <= 15 && T > 0);

  // the reference multiset L, g and H
  vector<pair<Class, ll>> L;
  { ifstream f(argv[3]); string line; getline(f, line); istringstream s(line); ll d, a, c, m; s >> d;
    while (s >> a >> c >> m) { REQUIRE(a < MAXA && c <= a && c >= 0 && m > 0); L.push_back({{(int)a, (int)c}, m}); } }
  REQUIRE(!L.empty());
  for (int a = 0; a < MAXA; a++) for (int c = 0; c <= a; c++) for (auto &[w, m] : L) g[a][c] += m * phi(a, c, w.first, w.second);
  Int H = 0;
  for (auto &[w, m] : L) H += (Int)m * g[w.first][w.second];
  REQUIRE(H < ((Int)1 << 58));                            // then scores stay far below 2^120
  const Int CELL = 64 * H, EIGHTH = 8 * H, GOAL = CELL * T;
  auto cells = [&](Int v) { return (double)v / (double)CELL; };          // for output only
  auto score = [&](const Option &o, Int lambda) { return lambda * g[o.a][o.c] + EIGHTH * (o.d - mu8 * o.D); };

  // The values 0 <= G <= 2H are covered by the core [H-w, H+w] and by outer intervals of doubling length. (G <= 2H is checked below.)
  const Int w = (Int)sqrt(64.0 * (double)H * width_cells), DROP = (Int)(budget_cells * 8) * EIGHTH;
  REQUIRE(w > 0 && w < H / 2);
  vector<Interval> outer;
  for (Int s = w; s < H; s *= 2) { outer.push_back({max<Int>(0, H - 2 * s), H - s}); outer.push_back({H + s, min<Int>(2 * H, H + 2 * s)}); }
  const Int lam1 = 2 * (H - w), lam2 = 2 * (H + w);       // l+u lies in [lam1, lam2] for every subinterval [l,u] of the core

  vector<Key> P = all_polyominoes();
  const size_t N = P.size();
  printf("n=%d T=%lld: %zu free polyominoes\n", n, T, N); fflush(stdout);

  // For every piece: best scores for the outer intervals; options that may occur in the core; collection into types.
  struct Partial { map<vector<Option>, ll> types; vector<Int> outer; Int max_G = 0, base_d = 0; } partial[THREADS];
  parallel(N, [&](int t, size_t from, size_t to) {
    Partial &z = partial[t];
    z.outer.assign(outer.size(), 0);
    vector<Option> all, kept;
    for (size_t i = from; i < to; i++) {
      int x[16], y[16];
      unpack(P[i], n, x, y);
      options(x, y, all);
      ll gmax = 0;
      for (auto &o : all) gmax = max(gmax, g[o.a][o.c]);
      z.max_G += gmax;
      for (size_t j = 0; j < outer.size(); j++) {
        Int b = NONE;
        for (auto &o : all) b = max(b, score(o, outer[j].l + outer[j].u));
        z.outer[j] += b;
      }
      // Drop o if ONE fixed option (b1 or b2) is better by more than DROP at both ends lam1, lam2. The difference of two scores is linear
      // in lambda, so it exceeds DROP in the whole core, and the price of o exceeds every budget <= DROP. (budget < DROP is checked below.)
      const Option *b1 = &all[0], *b2 = &all[0];
      for (auto &o : all) { if (score(o, lam1) > score(*b1, lam1)) b1 = &o; if (score(o, lam2) > score(*b2, lam2)) b2 = &o; }
      auto beats = [&](const Option &b, const Option &o) { return score(b, lam1) - score(o, lam1) > DROP && score(b, lam2) - score(o, lam2) > DROP; };
      kept.clear();
      for (auto &o : all) if (!beats(*b1, o) && !beats(*b2, o)) kept.push_back(o);
      sort(kept.begin(), kept.end());
      const int base = kept[0].d;                         // pieces whose d differ by a constant are the same type
      for (auto &o : kept) o.d -= base;
      z.base_d += base;
      z.types[kept]++;
    }
  });
  P.clear(); P.shrink_to_fit();
  map<vector<Option>, ll> merged;
  vector<Int> outer_sum(outer.size(), 0);
  Int max_G = 0, base_d = 0;
  for (auto &z : partial) {
    for (auto &[o, m] : z.types) merged[o] += m;
    for (size_t j = 0; j < outer.size(); j++) outer_sum[j] += z.outer[j];
    max_G += z.max_G; base_d += z.base_d;
  }
  REQUIRE(max_G <= 2 * H);                                // so the intervals cover all possible G
  Int worst = NONE;
  for (size_t j = 0; j < outer.size(); j++) worst = max(worst, outer_sum[j] - outer[j].l * outer[j].u + 4 * EIGHTH * mu8);
  REQUIRE(worst < GOAL);                                  // no selection with G in an outer interval reaches T
  vector<Type> types;
  ll total = 0;
  for (auto &[o, m] : merged) { types.push_back({o, m}); total += m; }
  REQUIRE(total == (ll)N);
  printf("%zu types; outer intervals stay %.1f cells below T\n", types.size(), cells(GOAL - worst)); fflush(stdout);

  // ---------------- the core: bisect until the intervals are short, then list all selections within the budget
  map<vector<pair<Class, ll>>, Int> found;                // multiset -> largest sum of d
  const Int short_enough = (Int)sqrt((double)CELL * 4 / 50);
  size_t leaves = 0, max_states = 0;
  double max_budget = 0;

  struct Choice { Int price; Option o; };
  struct Item { ll count; vector<Choice> choice; };       // a type with more than one affordable option; choice[0] has price 0
  struct State {                                          // changes compared with "every piece takes its option of price 0"
    map<Class, int> change; int D = 0, B = 0;
    bool operator<(const State &s) const { return tie(D, B, change) < tie(s.D, s.B, s.change); }
  };
  struct Info { Int price; ll d; };

  auto list_selections = [&](Int l, Int u, const vector<Int> &best, Int budget) {
    const Int lambda = l + u;
    vector<Item> items;
    map<Class, ll> ref;                                   // class counts, sums of D, B, d if every piece takes its best option
    ll D0 = 0, B0 = 0; Int d0 = base_d;
    for (size_t i = 0; i < types.size(); i++) {
      Item it{types[i].count, {}};
      for (auto &o : types[i].opt) { Int price = best[i] - score(o, lambda); if (price <= budget) it.choice.push_back({price, o}); }
      stable_sort(it.choice.begin(), it.choice.end(), [](const Choice &p, const Choice &q) { return p.price < q.price; });
      const Option &f = it.choice[0].o;
      ref[{f.a, f.c}] += it.count; D0 += it.count * f.D; B0 = (B0 + it.count * f.B) & 1; d0 += (Int)it.count * f.d;
      if (it.choice.size() > 1) items.push_back(it);
    }
    sort(items.begin(), items.end(), [](const Item &p, const Item &q) { return p.choice.size() < q.choice.size(); });
    const int K = items.size();

    // rest[i][D][B]: lower bound for the total price of a change (D,B) of (sum D, sum B) made by items i, i+1, ..., K-1.
    // Relaxation: every exchange may be used any number of times. Sums of D are kept in [-R,R]: the steps are at most 20 in absolute value,
    // so the steps of any solution with |total| <= R-20 can be ordered such that no partial sum leaves [-R,R].
    const int R = 70;
    const Int INF = (Int)1 << 120;
    typedef vector<array<Int, 2>> Table;
    vector<Table> rest(K + 1, Table(2 * R + 1, {INF, INF}));
    map<pair<int, int>, Int> step;                        // cheapest exchange with a given change (D,B)
    for (auto &t : rest) t[R][0] = 0;
    for (int i = K - 1; i >= 0; i--) {
      const Option &f = items[i].choice[0].o;
      for (auto &ch : items[i].choice) {
        pair<int, int> e(ch.o.D - f.D, ch.o.B ^ f.B);
        REQUIRE(abs(e.first) <= 20);
        if (e != make_pair(0, 0) && (!step.count(e) || ch.price < step[e])) step[e] = ch.price;
      }
      Table &t = rest[i];
      for (bool changed = true; changed;) {               // shortest paths (Bellman-Ford)
        changed = false;
        for (int D = 0; D <= 2 * R; D++) for (int B = 0; B < 2; B++) if (t[D][B] <= budget) for (auto &[e, price] : step) {
          int D2 = D + e.first;
          if (D2 < 0 || D2 > 2 * R) continue;
          Int &z = t[D2][B ^ e.second];
          if (t[D][B] + price < z) { z = t[D][B] + price; changed = true; }
        }
      }
    }
    auto completion = [&](int i, int D, int B) -> Int {   // least price that items i.. still have to pay to reach sum D = 4, sum B even
      ll need = 4 - D0 - D;
      return llabs(need) > R - 20 ? (Int)0 : rest[i][need + R][(B0 + B) & 1];
    };
    if (completion(0, 0, 0) > budget) return;

    // Equal changes, sum D and sum B mean equal F(M): only the state with the largest d is needed, and it has the smallest price.
    map<State, Info> states;
    states[State()] = {0, 0};
    for (int i = 0; i < K; i++) {
      const Option &f = items[i].choice[0].o;
      map<State, Info> reached = states, frontier = states;
      for (ll copy = 0; copy < items[i].count && !frontier.empty(); copy++) {      // one more piece of this type leaves its best option
        map<State, Info> next;
        for (auto &[s, info] : frontier) for (size_t j = 1; j < items[i].choice.size(); j++) {
          const Choice &ch = items[i].choice[j];
          const Int price = info.price + ch.price;
          if (price > budget) break;                      // choices are sorted by price
          State s2 = s;
          s2.D += ch.o.D - f.D; s2.B ^= ch.o.B ^ f.B;
          if (price + completion(i, s2.D, s2.B) > budget) continue;
          auto bump = [&](Class c, int k) { if ((s2.change[c] += k) == 0) s2.change.erase(c); };
          bump({f.a, f.c}, -1); bump({ch.o.a, ch.o.c}, 1);
          const ll d = info.d + ch.o.d - f.d;
          auto old = reached.find(s2);
          if (old != reached.end() && old->second.d >= d) continue;
          auto it = next.find(s2);
          if (it == next.end() || it->second.d < d) next[s2] = {price, d};
        }
        for (auto &[s, info] : next) reached[s] = info;
        frontier.swap(next);
        REQUIRE(reached.size() < 6000000);
      }
      max_states = max(max_states, reached.size());
      states.clear();
      for (auto &[s, info] : reached) if (info.price + completion(i + 1, s.D, s.B) <= budget) states[s] = info;
    }

    for (auto &[s, info] : states) {                      // the exact conditions
      if (D0 + s.D != 4 || ((B0 + s.B) & 1)) continue;
      map<Class, ll> count = ref;
      for (auto &[c, k] : s.change) count[c] += k;
      vector<pair<Class, ll>> M;
      for (auto &[c, k] : count) { REQUIRE(k >= 0); if (k && c.first) M.push_back({c, k}); }
      Int F64 = 0;
      for (auto &[v, p] : M) for (auto &[u2, q] : M) F64 += (Int)p * q * phi(v.first, v.second, u2.first, u2.second);
      const Int d = d0 + info.d;
      if (F64 + 8 * d < (Int)64 * T) continue;
      auto it = found.find(M);
      if (it == found.end() || it->second < d) found[M] = d;
    }
  };

  function<void(Int, Int)> search = [&](Int l, Int u) {
    vector<Int> best;
    Int bound = -l * u + 4 * EIGHTH * mu8 + EIGHTH * base_d;
    for (auto &t : types) {
      Int b = NONE;
      for (auto &o : t.opt) b = max(b, score(o, l + u));
      best.push_back(b); bound += t.count * b;
    }
    const Int budget = bound - GOAL;
    if (budget < 0) return;                               // nothing in [l,u] reaches T
    if (u - l > short_enough) { Int m = (l + u) / 2; search(l, m); search(m, u); return; }
    REQUIRE(budget < DROP);                               // dropped options cannot be afforded here
    leaves++; max_budget = max(max_budget, cells(budget));
    list_selections(l, u, best, budget);
  };
  search(H - w, H + w);

  printf("%zu short intervals, largest budget %.1f cells, at most %zu states; %zu multisets\n", leaves, max_budget, max_states, found.size());
  vector<string> lines;
  for (auto &[M, d] : found) {
    string s = to_string((ll)d);
    for (auto &[c, m] : M) s += " " + to_string(c.first) + " " + to_string(c.second) + " " + to_string(m);
    lines.push_back(s);
  }
  sort(lines.begin(), lines.end());
  ofstream f(argv[4]);
  for (auto &s : lines) f << s << "\n";
  f << "DONE " << lines.size() << "\n";
  f.close();
  REQUIRE(bool(f));
}
