// directions multiset.txt T maxstates out.txt [certificate with multipliers]
// (derived from ../lower-bound/directions.cpp: all parallel vectors are cut, multipliers can be read)
// Exact optimum of the directions for a FIXED multiset: least loss over all closed polygons (loss identity of the paper, Section 5), by dynamic
// programming over the classes with the state (x_k, y_k) of the four arcs and the one-arc bound for the remaining classes; then traceback.
// The four diagonal vectors are used as corners, one per quadrant. multiset.txt: line "8*sumDelta  a c m ..." and a line "END 1 T".
// Writes the numbers of vectors per arc and side if a polygon with area + sum Delta >= T exists.
#include <algorithm>
#include <array>
#include <atomic>
#include <thread>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
typedef long long ll;
typedef __int128 LL;
const ll INF = (ll)1 << 60;
static LL parse_int(const char *s) { LL v = 0; for (; *s >= '0' && *s <= '9'; s++) v = 10 * v + (*s - '0'); return v; }
static std::string to_str(LL v) { if (v < 0) return "-" + to_str(-v); std::string s; do { s.insert(s.begin(), char('0' + (int)(v % 10))); v /= 10; } while (v); return s; }
struct Class {
  ll a, c, m;
};
typedef std::array<int16_t, 8> State;
static void need(bool b, const char *m) {
  if (!b) {
    std::fprintf(stderr, "FATAL %s\n", m);
    std::exit(2);
  }
}
struct Map { // open addressing, least loss per state
  std::vector<State> k;
  std::vector<int64_t> v;
  size_t n = 0, mask = 0;
  void init(size_t cap) {
    k.assign(cap, State{});
    v.assign(cap, -1);
    n = 0;
    mask = cap - 1;
  }
  static size_t h(const State &s) {
    uint64_t q[2];
    std::memcpy(q, s.data(), 16);
    uint64_t x = q[0] * 0x9E3779B97F4A7C15ull;
    x ^= x >> 31;
    x = (x ^ q[1]) * 0xD6E8FEB86659FD93ull;
    return x ^ (x >> 32);
  }
  void put(const State &s, ll l) {
    if (2 * n >= mask + 1) {
      Map o;
      o.init(2 * (mask + 1));
      for (size_t i = 0; i <= mask; i++)
        if (v[i] >= 0) o.ins(k[i], v[i]);
      std::swap(*this, o);
    }
    ins(s, l);
  }
  void ins(const State &s, ll l) {
    size_t i = h(s) & mask;
    while (v[i] >= 0 && k[i] != s) i = (i + 1) & mask;
    if (v[i] < 0) {
      k[i] = s;
      v[i] = l;
      n++;
    } else if (l < v[i]) v[i] = l;
  }
};
// Whole vectors: parallel vectors are cut into parts of equal length. If the frequent members (m >= 12) of a family have sizes (in parts) with a common divisor
// G > 1, the numbers of parts per direction must be 0 mod G up to the rare members, which are distributed over the directions (search).
struct Whole {
  ll G = 1; std::vector<ll> rare;
  bool rec(size_t i, ll *r) const { if (i == rare.size()) { for (int k = 0; k < 8; k++) if (r[k]) return false; return true; }
    ll seen = 0; for (int k = 0; k < 8; k++) { if (seen >> r[k] & 1) continue; seen |= 1ll << r[k]; const ll o = r[k]; r[k] = ((o - rare[i]) % G + G) % G; const bool z = rec(i + 1, r); r[k] = o; if (z) return true; } return false; }
  bool ok(const ll *plus, const ll *minus, bool axis) const { if (G == 1) return true; ll r[8]; int odd = 0; for (int k = 0; k < 4; k++) { r[2 * k] = (axis ? plus[k] + minus[k] : plus[k]) % G; r[2 * k + 1] = axis ? 0 : minus[k] % G; } for (ll z : r) odd += z != 0; return odd <= (int)rare.size() && rec(0, r); }
};
struct Tab {
  int rx, ry;
  ll bx;
  std::vector<ll> t; // x-bx in [-rx,rx], |y|<=ry
  ll at(ll x, ll y) const {
    x -= bx;
    if (x < -rx || x > rx || y < -ry || y > ry) return INF;
    return t[(x + rx) * (2 * ry + 1) + y + ry];
  }
};
int main(int argc, char **argv) {
  need(argc >= 3, "usage");
  std::ifstream f(argv[1]);
  need(bool(f), "cannot open multiset file");
  bool ended = false;
  const LL T = parse_int(argv[2]);
  const size_t cap = argc > 3 ? std::atoll(argv[3]) : 60000000;
  std::string line;
  int id = 0;
  bool any = false, cut = false;
  LL best8 = 0;
  while (std::getline(f, line)) {
    need(!ended, "text after END line");
    if (line.rfind("END ", 0) == 0) {
      ll k = -1; std::string t;
      std::istringstream e(line.substr(4));
      e >> k >> t;
      need(k == id && parse_int(t.c_str()) == T, "END line does not match (count, T)");
      ended = true;
      continue;
    }
    std::istringstream in(line);
    ll d;
    need(bool(in >> d), "format");
    std::vector<Class> cl, dg, orig;
    ll a, c, m, Q = 1, X = 0;
    while (in >> a >> c >> m) {
      need(a >= c && c >= 0 && a > 0 && m > 0, "class");
      Q = std::lcm(Q, a);
      if (c) Q = std::lcm(Q, c);
      X += a * m;
      (a == c ? dg : cl).push_back({a, c, m});
    }
    { // relaxation: vectors of one slope are cut into equal parts (a superset of the polygons, same F)
      auto rel = [](std::vector<Class> &z) {
        std::vector<Class> o;
        for (auto &u : z) {
          bool ok = false;
          for (auto &v : o)
              if (v.a * u.c == u.a * v.c) {
                const ll g = std::gcd(v.a, u.a), L = v.a * v.m + u.a * u.m;
                v.c = v.c * g / v.a;
                v.a = g;
                v.m = L / g;
                ok = true;
                break;
              }
          if (!ok) o.push_back(u);
        }
        z = o;
      };
      orig = cl;
      rel(cl);
      rel(dg);
      Q = 1;
      for (auto &u : cl) {
        Q = std::lcm(Q, u.a);
        if (u.c) Q = std::lcm(Q, u.c);
      }
    }
    need(Q < (1ll << 33) && X < (1ll << 44), "range");
    // slope order; inside a slope the class with the least a*m last (its table windows are the ones that grow)
    std::sort(cl.begin(), cl.end(), [](const Class &u, const Class &v) {
      ll l = u.c * v.a, r = v.c * u.a;
      return l != r ? l < r : u.a * u.m > v.a * v.m;
    });
    std::vector<Whole> whole(cl.size());
    for (size_t i = 0; i < cl.size(); i++) {
      ll G = 0, all = 0;
      for (auto &u : orig) if (u.a * cl[i].c == cl[i].a * u.c) { const ll z = u.a / cl[i].a; all = std::gcd(all, z); if (u.m >= 12) G = std::gcd(G, z); }
      if (G == 0) { if (cl[i].m) std::printf("(family %lld %lld has only rare members) ", cl[i].a, cl[i].c); G = 1; }
      need(G < 60, "divisor");
      whole[i].G = G;
      if (G > 1) { for (auto &u : orig) if (u.m < 12 && u.a * cl[i].c == cl[i].a * u.c && (u.a / cl[i].a) % G) whole[i].rare.insert(whole[i].rare.end(), u.m, u.a / cl[i].a); std::printf("(family %lld %lld: divisor %lld, %zu rare) ", cl[i].a, cl[i].c, G, whole[i].rare.size()); }
    }
    std::vector<Class> al = cl;
    al.insert(al.end(), dg.begin(), dg.end());
    LL F64 = 0;
    for (auto &u : al)
      for (auto &v : al) F64 += (LL)u.m * v.m * std::max(u.a * (v.a + v.c), (u.a + u.c) * v.a);
    const LL bb = (F64 + 8 * d - (LL)64 * T) * 4 * Q;
    const ll ex = (ll)(F64 + 8 * d - (LL)64 * T);
    std::printf("%d: F+Delta = T + %lld/64, ", ++id, ex);
    need(bb < ((LL)1 << 50), "budget range");
    const ll budget = (ll)bb;
    if (budget < 0) {
      std::puts("below target");
      continue;
    }
    const int n = cl.size();
    std::vector<ll> ds(n), dt(n), mu(n), XC(n);
    ll Xc = 0;
    for (int i = 0; i < n; i++) {
      const ll A = cl[i].a, C = cl[i].c;
      Xc += A * cl[i].m;
      XC[i] = Xc;
      ds[i] = (i + 1 < n ? Q / cl[i + 1].a * cl[i + 1].c : Q) - Q / A * C;
      dt[i] = C ? Q / C * A - (i + 1 < n ? Q / cl[i + 1].c * cl[i + 1].a : Q) : 0;
      need(ds[i] >= 0 && dt[i] >= 0, "order");
      ll g = 0;
      for (int j = 0; j <= i; j++) g = std::gcd(g, cl[j].a);
      g *= 4;
      ll r = ((-Xc) % g + g) % g;
      mu[i] = r ? -ds[i] * (r + (r - g)) : 0;
    } // e runs over r+gZ; mu = slope of the convex hull of ds e^2 at 0
    if (argc > 5) { // multipliers from a certificate (line 'L ...' number id)
      std::ifstream g(argv[5]); std::string l; int k = 0;
      while (std::getline(g, l)) if (l[0] == 'L' && ++k == id) { std::istringstream z(l.substr(2)); ll v; int i = 0; while (z >> v) { need(i < n, "multipliers"); mu[i++] = v; } need(i == n, "number of multipliers"); }
    }
    // windows: a state outside has a single term > budget (or leads to one)
    std::vector<Tab> W(n);
    auto isq = [&](ll q) {
      ll r = 0;
      while ((r + 1) * (r + 1) <= q) r++;
      return r;
    };
    for (int i = n - 1; i >= 0; i--) {
      Tab &t = W[i];
      ll rx = INF, ry = INF;
      if (ds[i]) rx = isq(budget / ds[i]) / 4 + 2;
      if (dt[i]) ry = isq(budget / (16 * dt[i])) + 1;
      if (!cl[i].c) ry = 0;
      if (i + 1 < n) {
        rx = std::min<ll>(rx, W[i + 1].rx + cl[i + 1].a * cl[i + 1].m + 2);
        ry = std::min<ll>(ry, W[i + 1].ry + cl[i + 1].c * cl[i + 1].m);
      }
      need(rx < 30000 && ry < 30000, "window");
      need((LL)16 * 4 * ((LL)ds[i] * (rx + 30) * (rx + 30) + (LL)dt[i] * ry * ry) < ((LL)1 << 59), "term range");
      t.rx = rx;
      t.ry = ry;
      t.bx = XC[i] / 4;
    }
    // W_i(x,y) = term_i + mu_i e + V_{i+1}(x,y), V_i(x,y) = min over p,q of W_i(x+a p,y+c q), V_n = 0
    auto V = [&](int i, ll x, ll y) {
      if (i == n) return (ll)0;
      const Tab &t = W[i];
      const ll A = cl[i].a, C = cl[i].c, M = cl[i].m;
      ll b = INF;
      ll p0 = std::max<ll>(0, (t.bx - t.rx - x) / A), p1 = std::min<ll>(M, (t.bx + t.rx - x) / A);
      for (ll p = p0; p <= p1; p++) {
        if (!C) {
          b = std::min(b, t.at(x + A * p, y));
          continue;
        }
        ll q0 = -p, q1 = p;
        if (y + C * q0 < -t.ry) q0 += 2 * ((-t.ry - y - C * q0) / (2 * C));
        if (y + C * q1 > t.ry) q1 -= 2 * ((y + C * q1 - t.ry) / (2 * C));
        for (ll q = q0; q <= q1; q += 2) b = std::min(b, t.at(x + A * p, y + C * q));
      }
      return b;
    };
    auto fill = [&]() {
      for (int i = n - 1; i >= 0; i--) {
        Tab &t = W[i];
        const int h = 2 * t.ry + 1;
        t.t.assign((size_t)(2 * t.rx + 1) * h, INF);
        ll gx = 0, gy = 0;
        for (int j = 0; j <= i; j++) gx = std::gcd(gx, cl[j].a), gy = std::gcd(gy, cl[j].c);
        for (int u = 0; u <= 2 * t.rx; u++)
          for (int y = 0; y <= t.ry; y++) {
            const ll x = t.bx - t.rx + u;
            if (x < 0 || x % gx || (gy ? y % gy : y)) continue; // unreachable values stay INF
            const ll e = 4 * x - XC[i], w = ds[i] * e * e + 16 * dt[i] * y * y;
            if (w > budget) continue;
            ll z = V(i + 1, x, y);
            if (z < INF) {
              z += w + mu[i] * e;
              t.t[(size_t)u * h + t.ry + y] = t.t[(size_t)u * h + t.ry - y] = z;
            }
          }
      }
    };
    // any integers mu are valid; supergradient ascent of the one-arc bound 4 V_0 (gradient: e along the optimal one-arc path)
    fill();
    {
      const int IT = std::getenv("MUIT") ? std::atoi(std::getenv("MUIT")) : 400;
      ll bv = V(0, 0, 0);
      std::vector<ll> bm = mu;
      double st = 1;
      int bad = 0;
      for (int it = 0; it < IT && bv < INF && 4 * bv <= budget; it++) {
        ll x = 0, y = 0;
        std::vector<double> gr(n);
        double nn = 0;
        for (int i = 0; i < n; i++) {
          const ll A = cl[i].a, C = cl[i].c, M = cl[i].m;
          ll b = INF, bx = 0, by = 0;
          for (ll p = std::max<ll>(0, (W[i].bx - W[i].rx - x) / A); p <= M && x + A * p <= W[i].bx + W[i].rx; p++)
            for (ll q = C ? -std::min(p, (W[i].ry + std::llabs(y)) / std::max<ll>(C, 1) + 2) : 0; q <= (C ? p : 0); q++) {
              if (C && ((q + p) & 1)) continue;
              if (C && y + C * q > W[i].ry) break;
              const ll z = W[i].at(x + A * p, y + C * q);
              if (z < b) b = z, bx = x + A * p, by = y + C * q;
            }
          x = bx;
          y = by;
          const double e = 4 * x - XC[i];
          gr[i] = ds[i] ? e / std::max<double>(1, ds[i]) * 1.0 : 0;
          gr[i] = e * ds[i];
          nn += e * e * ds[i];
        }
        if (nn <= 0) break;
        const double step = st * (0.06 * budget) / 4 / nn;
        for (int i = 0; i < n; i++) mu[i] += (ll)std::llround(step * gr[i]);
        fill();
        const ll v = V(0, 0, 0);
        if (v > bv && v < INF) bv = v, bm = mu, bad = 0;
        else if (++bad >= 6) st *= .6, bad = 0, mu = bm;
      }
      if (IT) {
        std::printf("[mu: %.3f] ", 4.0 * bv / (256.0 * Q));
        mu = bm;
        fill();
      }
    }
    const ll v0 = V(0, 0, 0);
    std::printf("least loss without links %.3f, ", v0 >= INF ? -1.0 : 4.0 * v0 / (256.0 * Q));
    std::fflush(stdout);
    std::vector<Map> lay;
    ll fx[4], fy[4];
    Map cur, nx;
    cur.init(1024);
    if (v0 < INF && 4 * v0 <= budget) cur.put(State{}, 0);
    size_t peak = 1;
    bool over = false;
    struct Ch {
      ll p;
      int x, y;
      ll w, f;
    };
    for (int i = 0; i < n && !over; i++) {
      const ll A = cl[i].a, C = cl[i].c, M = cl[i].m;
      const Tab &t = W[i];
      nx.init(1 << 16);
      {
        // four arcs: options per arc within the budget; pairs of arcs (0,1) and (2,3) are joined over the number of vectors used
        const int NT = std::getenv("NT") ? std::atoi(std::getenv("NT")) : 4;
        std::vector<Map> part(NT);
        std::atomic<size_t> next{0}, total{0};
        std::atomic<bool> full{false};
        auto work = [&](int tid) {
          Map &out = part[tid];
          out.init(1 << 12);
          std::vector<Ch> o[4];
          struct Pair { ll s; int i, j; ll f; };
          std::vector<Pair> P, R;
          const ll bp = i ? W[i - 1].bx : 0;
          size_t counted = 0;
          while (!full) {
            const size_t from = next.fetch_add(256);
            if (from > cur.mask) break;
            for (size_t si = from; si < from + 256 && si <= cur.mask; si++) {
              if (cur.v[si] < 0) continue;
              const State S = cur.k[si];
              const ll L = cur.v[si], B = budget - L;
              ll mn[4], sum = 0;
              for (int k = 0; k < 4; k++) {
                o[k].clear();
                const ll x0 = S[2 * k] + bp, y0 = S[2 * k + 1];
                mn[k] = INF;
                const ll p0 = std::max<ll>(0, (t.bx - t.rx - x0) / A), p1 = std::min<ll>(M, (t.bx + t.rx - x0) / A);
                for (ll p = p0; p <= p1; p++) {
                  ll q = C ? -p : 0;
                  if (C && y0 + C * q < -t.ry) q += 2 * ((-t.ry - y0 - C * q + 2 * C - 1) / (2 * C));
                  for (; q <= (C ? p : 0) && y0 + C * q <= t.ry; q += 2) {
                    const ll x = x0 + A * p, y = y0 + C * q, z = t.at(x, y);
                    if (z >= INF) continue;
                    const ll e = 4 * x - XC[i];
                    o[k].push_back({p, (int)(x - t.bx), (int)y, ds[i] * e * e + 16 * dt[i] * y * y, z});
                    mn[k] = std::min(mn[k], z);
                  }
                }
                if (mn[k] >= INF) { sum = INF; break; }
                sum += mn[k];
              }
              if (sum > B) continue;
              for (int k = 0; k < 4; k++) {
                const ll lim = B - (sum - mn[k]);
                auto &z = o[k];
                z.erase(std::remove_if(z.begin(), z.end(), [&](const Ch &c) { return c.f > lim; }), z.end());
                std::sort(z.begin(), z.end(), [](const Ch &u, const Ch &v) { return u.f < v.f; });
              }
              auto pairs = [&](std::vector<Pair> &V, int k, int l, ll lim, int sign) {
                V.clear();
                for (int a = 0; a < (int)o[k].size(); a++) for (int b = 0; b < (int)o[l].size(); b++) {
                  const ll f = o[k][a].f + o[l][b].f;
                  if (f > lim) break;
                  const ll s = o[k][a].p + o[l][b].p;
                  V.push_back({sign > 0 ? s : M - s, a, b, f});
                }
                std::sort(V.begin(), V.end(), [](const Pair &u, const Pair &v) { return u.s != v.s ? u.s < v.s : u.f < v.f; });
              };
              pairs(P, 0, 1, B - mn[2] - mn[3], 1);
              pairs(R, 2, 3, B - mn[0] - mn[1], -1);
              for (size_t a = 0, b = 0; a < P.size() && b < R.size();) {
                if (P[a].s < R[b].s) { a++; continue; }
                if (P[a].s > R[b].s) { b++; continue; }
                size_t b1 = b;
                while (b1 < R.size() && R[b1].s == P[a].s) b1++;
                const ll s = P[a].s;
                for (; a < P.size() && P[a].s == s; a++) for (size_t c = b; c < b1 && P[a].f + R[c].f <= B; c++) {
                  const Ch &z0 = o[0][P[a].i], &z1 = o[1][P[a].j], &z2 = o[2][R[c].i], &z3 = o[3][R[c].j];
                  if (whole[i].G > 1) { const ll p[4] = {z0.p, z1.p, z2.p, z3.p}; ll q[4], pl[4], mi[4]; const int yy[4] = {z0.y, z1.y, z2.y, z3.y}; for (int k = 0; k < 4; k++) { q[k] = C ? (yy[k] - S[2 * k + 1]) / C : p[k]; pl[k] = (p[k] + q[k]) / 2; mi[k] = (p[k] - q[k]) / 2; } if (!whole[i].ok(pl, mi, !C)) continue; }
                  std::array<std::pair<int, int>, 4> v{{{z0.x, std::abs(z0.y)}, {z1.x, std::abs(z1.y)}, {z2.x, std::abs(z2.y)}, {z3.x, std::abs(z3.y)}}};
                  std::sort(v.begin(), v.end());
                  State N;
                  for (int k = 0; k < 4; k++) N[2 * k] = v[k].first, N[2 * k + 1] = v[k].second;
                  out.put(N, L + z0.w + z1.w + z2.w + z3.w);
                }
                b = b1;
              }
              if (out.n > counted + 10000) { total += out.n - counted; counted = out.n; if (total > cap) { full = true; break; } }
            }
          }
        };
        std::vector<std::thread> th;
        for (int k = 0; k < NT; k++) th.emplace_back(work, k);
        for (auto &x : th) x.join();
        over = full;
        for (auto &m : part) {
          if (!over) for (size_t k = 0; k <= m.mask; k++) if (m.v[k] >= 0) nx.put(m.k[k], m.v[k]);
          m = Map();
        }
        if (nx.n > cap) over = true;
      }
      lay.push_back(cur);
      std::swap(cur, nx);
      peak = std::max(peak, cur.n);
      if (std::getenv("VERB")) std::printf("[%lld,%lld:%zu] ", A, C, cur.n), std::fflush(stdout);
    }
    if (over) {
      cut = true;
      std::printf("STATE LIMIT, undecided (peak %zu)\n", peak);
      std::fflush(stdout);
      continue;
    }
    need(dg.size() <= 1, "diagonal");
    const ll dA = dg.empty() ? 1 : dg[0].a, dM = dg.empty() ? 0 : dg[0].m;
    ll loss = INF;
    const ll bn = n ? W[n - 1].bx : 0;
    for (size_t si = 0; si <= cur.mask; si++) {
      if (cur.v[si] < 0) continue;
      const State &S = cur.k[si];
      const ll L = cur.v[si];
      if (L >= loss) continue;
      int p[4] = {0, 1, 2, 3};
      do
        for (int g = 0; g < 16; g++) {
          ll x[4], y[4];
          for (int k = 0; k < 4; k++) x[k] = S[2 * p[k]] + bn, y[k] = (g >> k & 1) ? -S[2 * p[k] + 1] : S[2 * p[k] + 1];
          need(dM == 4 || dM == 0, "only 4 corners");
          if (x[0] - y[1] - x[2] + y[3] || y[0] + x[1] - y[2] - x[3]) continue;
          const ll z = y[0] - y[1] + y[2] - y[3];
          if ((LL)8 * Q * z * z <= budget && L + 8 * Q * z * z < loss) {
            loss = L + 8 * Q * z * z;
            for (int k = 0; k < 4; k++) fx[k] = x[k], fy[k] = y[k];
          }
        }
      while (std::next_permutation(p, p + 4));
    }
    if (loss > budget) std::printf("none >= %s (peak %zu states)\n", to_str(T).c_str(), peak);
    else {
      const ll v = budget - loss;
      need(v % (32 * Q) == 0, "value not a multiple of 1/8");
      const LL v8 = v / (32 * Q) + 8 * T;
      std::printf("best %s/8 (peak %zu states)\n", to_str(v8).c_str(), peak);
      if (!any || v8 > best8) best8 = v8;
      any = true;
      std::ofstream o4(argv[4]);
      o4 << "A8 " << to_str(v8) << "\n";
      ll L = -1;
      auto look = [&](Map &mp, ll bx, const ll *x, const ll *y) -> ll {
        std::array<std::pair<int, int>, 4> v;
        for (int k = 0; k < 4; k++) v[k] = {(int)(x[k] - bx), (int)std::llabs(y[k])};
        std::sort(v.begin(), v.end());
        State N;
        for (int k = 0; k < 4; k++) N[2 * k] = v[k].first, N[2 * k + 1] = v[k].second;
        size_t i = Map::h(N) & mp.mask;
        while (mp.v[i] >= 0) {
          if (mp.k[i] == N) return mp.v[i];
          i = (i + 1) & mp.mask;
        }
        return -1;
      };
      lay.push_back(cur);
      L = look(lay[n], W[n - 1].bx, fx, fy);
      need(L >= 0, "final state");
      for (int i = n - 1; i >= 0; i--) {
        const ll A = cl[i].a, C = cl[i].c, M = cl[i].m;
        ll w = 0;
        for (int k = 0; k < 4; k++) {
          const ll e = 4 * fx[k] - XC[i];
          w += ds[i] * e * e + 16 * dt[i] * fy[k] * fy[k];
        }
        bool ok = false;
        const ll want = L - w, bp = i ? W[i - 1].bx : 0;
        for (size_t si = 0; si <= lay[i].mask && !ok; si++) { // a predecessor state with the right loss, up to order and signs
          if (lay[i].v[si] != want) continue;
          const State &Z = lay[i].k[si];
          int o[4] = {0, 1, 2, 3};
          do for (int g = 0; g < 16 && !ok; g++) {
            ll P[4], q[4], x[4], y[4], sum = 0;
            bool good = true;
            for (int k = 0; k < 4 && good; k++) {
              x[k] = Z[2 * o[k]] + bp;
              y[k] = g >> k & 1 ? -Z[2 * o[k] + 1] : Z[2 * o[k] + 1];
              const ll u = fx[k] - x[k], z = fy[k] - y[k];
              good = u >= 0 && u % A == 0 && (C ? z % C == 0 : z == 0);
              if (!good) break;
              P[k] = u / A; sum += P[k];
              q[k] = C ? z / C : P[k];
              good = std::llabs(q[k]) <= P[k] && ((q[k] - P[k]) & 1) == 0;
            }
            if (!good || sum != M) continue;
            { ll pl[4], mi[4]; for (int k = 0; k < 4; k++) pl[k] = (P[k] + q[k]) / 2, mi[k] = (P[k] - q[k]) / 2; if (!whole[i].ok(pl, mi, !C)) continue; }
            for (int k = 0; k < 4; k++) {
              o4 << "R " << A << " " << C << " " << k << " " << (P[k] + q[k]) / 2 << " " << (P[k] - q[k]) / 2 << "\n";
              fx[k] = x[k];
              fy[k] = y[k];
            }
            ok = true;
          } while (!ok && std::next_permutation(o, o + 4));
        }
        need(ok, "traceback");
        L = want;
      }
    }
    std::fflush(stdout);
  }
  need(ended, "no END line: multiset list incomplete");
  std::printf("COUNT %d multisets\n", id);
  if (cut) std::puts("INCOMPLETE");
  if (any) std::printf("MAX %s/8\n", to_str(best8).c_str());
  else std::puts("MAX none");
}
