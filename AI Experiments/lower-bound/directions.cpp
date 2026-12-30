// directions multiset.txt T maxstates out.txt
// Exact optimum of the directions for a FIXED multiset: least loss over all closed polygons (loss identity of the paper, Section 5), by dynamic
// programming over the classes with the state (x_k, y_k) of the four arcs and the one-arc bound for the remaining classes; then traceback.
// The four diagonal vectors are used as corners, one per quadrant. multiset.txt: line "8*sumDelta  a c m ..." and a line "END 1 T".
// Writes the numbers of vectors per arc and side if a polygon with area + sum Delta >= T exists.
#include <algorithm>
#include <array>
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
  const ll T = std::atoll(argv[2]);
  const size_t cap = argc > 3 ? std::atoll(argv[3]) : 60000000;
  std::string line;
  int id = 0;
  bool any = false, cut = false;
  ll best8 = 0;
  while (std::getline(f, line)) {
    need(!ended, "text after END line");
    if (line.rfind("END ", 0) == 0) {
      ll k = -1, t = -1;
      std::istringstream e(line.substr(4));
      e >> k >> t;
      need(k == id && t == T, "END line does not match (count, T)");
      ended = true;
      continue;
    }
    std::istringstream in(line);
    ll d;
    need(bool(in >> d), "format");
    std::vector<Class> cl, dg;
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
          if (u.m >= 12)
            for (auto &v : o)
              if (v.m >= 12 && v.a * u.c == u.a * v.c) {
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
      rel(cl);
      rel(dg);
      Q = 1;
      for (auto &u : cl) {
        Q = std::lcm(Q, u.a);
        if (u.c) Q = std::lcm(Q, u.c);
      }
    }
    need(Q < (1ll << 27) && X < (1ll << 40), "range");
    // slope order; inside a slope the class with the least a*m last (its table windows are the ones that grow)
    std::sort(cl.begin(), cl.end(), [](const Class &u, const Class &v) {
      ll l = u.c * v.a, r = v.c * u.a;
      return l != r ? l < r : u.a * u.m > v.a * v.m;
    });
    std::vector<Class> al = cl;
    al.insert(al.end(), dg.begin(), dg.end());
    LL F64 = 0;
    for (auto &u : al)
      for (auto &v : al) F64 += (LL)u.m * v.m * std::max(u.a * (v.a + v.c), (u.a + u.c) * v.a);
    const LL bb = (F64 + 8 * d - (LL)64 * T) * 4 * Q;
    const ll ex = (ll)(F64 + 8 * d - (LL)64 * T);
    std::printf("%d: F+Delta = T + %lld/64, ", ++id, ex);
    need(bb < ((LL)1 << 46), "budget range");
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
      need((LL)16 * std::max(ds[i], dt[i]) * std::max(rx + 30, ry) * std::max(rx + 30, ry) * 4 < ((LL)1 << 59), "term range");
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
      int p;
      int x, y;
      ll w, f;
    };
    std::vector<Ch> o[4];
    std::vector<std::vector<Ch>> last;
    for (int i = 0; i < n && !over; i++) {
      const ll A = cl[i].a, C = cl[i].c, M = cl[i].m;
      const Tab &t = W[i];
      nx.init(1 << 16);
      last.resize(M + 1);
      for (size_t si = 0; si <= cur.mask; si++) {
        if (cur.v[si] < 0) continue;
        const State S = cur.k[si];
        const ll L = cur.v[si];
        const ll bp = i ? W[i - 1].bx : 0;
        const ll B = budget - L;
        ll mn[4], sum = 0;
        for (int k = 0; k < 4; k++) {
          o[k].clear();
          const ll x0 = S[2 * k] + bp, y0 = S[2 * k + 1];
          mn[k] = INF;
          ll p0 = std::max<ll>(0, (t.bx - t.rx - x0) / A), p1 = std::min<ll>(M, (t.bx + t.rx - x0) / A);
          for (ll p = p0; p <= p1; p++)
            for (ll q = C ? -p : 0; q <= (C ? p : 0); q += 2) {
              const ll x = x0 + A * p, y = y0 + C * q;
              if (C && (y < -t.ry)) {
                ll s = (-t.ry - y) / (2 * C);
                if (s > 0) { q += 2 * (s - 1); }
                continue;
              }
              if (y > t.ry) break;
              const ll z = t.at(x, y);
              if (z >= INF) continue;
              const ll e = 4 * x - XC[i];
              o[k].push_back({(int)p, (int)(x - t.bx), (int)y, ds[i] * e * e + 16 * dt[i] * y * y, z});
              mn[k] = std::min(mn[k], z);
            }
          if (mn[k] >= INF) {
            sum = INF;
            break;
          }
          sum += mn[k];
        }
        if (sum > B) continue;
        for (int k = 0; k < 4; k++) {
          const ll lim = B - (sum - mn[k]);
          auto &z = o[k];
          z.erase(std::remove_if(z.begin(), z.end(), [&](const Ch &c) { return c.f > lim; }), z.end());
          std::sort(z.begin(), z.end(), [](const Ch &u, const Ch &v) { return u.f < v.f; });
        }
        for (auto &z : last) z.clear();
        for (auto &z : o[3]) last[z.p].push_back(z);
        for (auto &z0 : o[0]) {
          const ll l0 = z0.f;
          if (l0 + mn[1] + mn[2] + mn[3] > B) break;
          for (auto &z1 : o[1]) {
            const ll l1 = l0 + z1.f;
            if (l1 + mn[2] + mn[3] > B) break;
            if (z0.p + z1.p > M) continue;
            for (auto &z2 : o[2]) {
              const ll l2 = l1 + z2.f;
              if (l2 + mn[3] > B) break;
              const int r = M - z0.p - z1.p - z2.p;
              if (r < 0) continue;
              for (auto &z3 : last[r]) {
                if (l2 + z3.f > B) break;
                std::array<std::pair<int, int>, 4> v{
                    {{z0.x, std::abs(z0.y)}, {z1.x, std::abs(z1.y)}, {z2.x, std::abs(z2.y)}, {z3.x, std::abs(z3.y)}}};
                std::sort(v.begin(), v.end());
                State N;
                for (int k = 0; k < 4; k++) N[2 * k] = v[k].first, N[2 * k + 1] = v[k].second;
                nx.put(N, L + z0.w + z1.w + z2.w + z3.w);
              }
            }
          }
        }
        if (nx.n > cap) {
          over = true;
          break;
        }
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
    if (loss > budget) std::printf("none >= %lld (peak %zu states)\n", T, peak);
    else {
      const ll v = budget - loss;
      need(v % (32 * Q) == 0, "value not a multiple of 1/8");
      const ll v8 = v / (32 * Q) + 8 * T;
      std::printf("best %lld/8 (peak %zu states)\n", v8, peak);
      if (!any || v8 > best8) best8 = v8;
      any = true;
      std::ofstream o4(argv[4]);
      o4 << "A8 " << v8 << "\n";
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
        struct Q4 {
          ll p, q, x, y;
        };
        std::vector<Q4> c[4];
        ll w = 0;
        for (int k = 0; k < 4; k++) {
          const ll e = 4 * fx[k] - XC[i];
          w += ds[i] * e * e + 16 * dt[i] * fy[k] * fy[k];
          for (ll p = 0; p <= M && A * p <= fx[k]; p++) {
            const ll x = fx[k] - A * p;
            if (i ? (std::llabs(x - W[i - 1].bx) > W[i - 1].rx) : x != 0) continue;
            for (ll q = C ? -p : 0; q <= (C ? p : 0); q += 2) {
              const ll y = fy[k] - C * q;
              if (i ? std::llabs(y) > W[i - 1].ry : y != 0) continue;
              c[k].push_back({p, q, x, y});
            }
          }
        }
        bool ok = false;
        const ll want = L - w;
        std::vector<std::vector<Q4>> l3(M + 1);
        for (auto &z : c[3]) l3[z.p].push_back(z);
        for (auto &a0 : c[0]) {
          for (auto &a1 : c[1]) {
            if (a0.p + a1.p > M) continue;
            for (auto &a2 : c[2]) {
              const ll rr = M - a0.p - a1.p - a2.p;
              if (rr < 0) continue;
              for (auto &a3 : l3[rr]) {
                ll x[4] = {a0.x, a1.x, a2.x, a3.x}, y[4] = {a0.y, a1.y, a2.y, a3.y};
                if (look(lay[i], i ? W[i - 1].bx : 0, x, y) != want) continue;
                ll P[4] = {a0.p, a1.p, a2.p, a3.p}, q[4] = {a0.q, a1.q, a2.q, a3.q};
                for (int k = 0; k < 4; k++) {
                  o4 << "R " << A << " " << C << " " << k << " " << (C ? (P[k] + q[k]) / 2 : P[k]) << " "
                     << (C ? (P[k] - q[k]) / 2 : 0) << "\n";
                  fx[k] = x[k];
                  fy[k] = y[k];
                }
                ok = true;
                break;
              }
              if (ok) break;
            }
            if (ok) break;
          }
          if (ok) break;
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
  if (any) std::printf("MAX %lld/8\n", best8);
  else std::puts("MAX none");
}
