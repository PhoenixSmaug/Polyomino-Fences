// The one-arc bound V(lambda) of the paper (Section 5), in integers. Used by check.cpp and find_multipliers.cpp.
//
// Units. Coordinates are doubled. Let Q be a common denominator of all slopes s_j = c_j/a_j and t_j = a_j/c_j. Everything is multiplied by
// 256 Q, so that one cell is 256 Q units. With e_j = 4 x_j - X_j (doubled x_j, X_j) the loss identity becomes
//   256 Q (F(M) - area)  =  sum over the four arcs of  sum_j [ ds_j e_j^2 + 16 dt_j y_j^2 ]  +  (a square),   ds_j = Q(s_{j+1}-s_j), dt_j = Q(t_j-t_{j+1}).
// For integers lambda_j let  V = min over one-arc paths of  sum_j [ ds_j e_j^2 + 16 dt_j y_j^2 + lambda_j e_j ].
// Since the e_j of the four arcs add up to 0,  256 Q (F(M) - area) >= 4 V.   M is excluded for the target T if 4 V > budget := 256 Q (F(M) + sum Delta - T).
//
// Restriction of the paths. If a polygon with area + sum Delta >= T exists, its loss is at most the budget, and so is every single (nonnegative) term.
// Therefore only states with  ds_j e_j^2 + 16 dt_j y_j^2 <= budget  have to be considered. If no path with this property exists, M is excluded as well.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <string>
#include <sstream>
#include <vector>
typedef long long ll;
typedef __int128 Int;
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "REQUIREMENT FAILED: %s (%s, line %d)\n", #x, __FILE__, __LINE__); exit(3); } } while (0)
const ll NO_PATH = 1LL << 61;
inline Int parse_int(const std::string &s) { REQUIRE(!s.empty() && s.size() < 36); Int v = 0; for (char c : s) { REQUIRE(c >= '0' && c <= '9'); v = 10 * v + (c - '0'); } return v; }   // areas exceed 64 bits from n = 20 on
inline std::string to_str(Int v) { REQUIRE(v >= 0); std::string s; do { s.insert(s.begin(), char('0' + (int)(v % 10))); v /= 10; } while (v); return s; }

struct Problem {
  struct Class { ll a, c, m; };
  std::vector<Class> cls;                // classes with c < a, by increasing slope; parallel vectors are cut into equal parts
  std::vector<ll> X, ds, dt;
  ll Q = 1, budget = 0;

  // line: "d a c m a c m ..." with d = 8 sum Delta and doubled classes (a,c) of multiplicity m
  Problem(const std::string &line, Int T) {
    std::istringstream in(line);
    ll d, a, c, m;
    REQUIRE(bool(in >> d));
    struct Slope { ll part = 0, length = 0; };           // lengths in multiples of the primitive vector
    std::map<std::pair<ll, ll>, Slope> slope;
    while (in >> a >> c >> m) {
      REQUIRE(a > 0 && c >= 0 && c <= a && m > 0);
      ll h = std::gcd(a, c);
      Slope &s = slope[{a / h, c / h}];
      s.part = std::gcd(s.part, h); s.length += h * m;
    }
    REQUIRE(in.eof() && !slope.empty());
    Int F64 = 0;                                          // 64 F(M); F is additive for parallel vectors
    for (auto &[u, x] : slope) for (auto &[w, y] : slope)
      F64 += (Int)x.length * y.length * std::max(u.first * (w.first + w.second), (u.first + u.second) * w.first);
    for (auto &[u, x] : slope) if (u.second < u.first) cls.push_back({u.first * x.part, u.second * x.part, x.length / x.part});
    std::sort(cls.begin(), cls.end(), [](const Class &p, const Class &q) { return p.c * q.a < q.c * p.a; });
    for (auto &z : cls) { Q = std::lcm(Q, z.a); if (z.c) Q = std::lcm(Q, z.c); REQUIRE(Q < (1LL << 36)); }
    Int b = (F64 + 8 * (Int)d - 64 * T) * 4 * Q;
    REQUIRE(b < ((Int)1 << 50) && b > -((Int)1 << 100));
    budget = b < 0 ? -1 : (ll)b;
    ll sum = 0;
    for (size_t j = 0; j < cls.size(); j++) {
      const Class &z = cls[j];
      const bool last = j + 1 == cls.size();
      sum += z.a * z.m;
      X.push_back(sum);
      ds.push_back((last ? Q : Q / cls[j + 1].a * cls[j + 1].c) - Q / z.a * z.c);
      dt.push_back(z.c ? Q / z.c * z.a - (last ? Q : Q / cls[j + 1].c * cls[j + 1].a) : 0);
      REQUIRE(ds[j] > 0 && (z.c == 0 || dt[j] > 0));
    }
  }
  double cells(double v) const { return v / (256.0 * Q); }

  // V(lambda) by dynamic programming over the classes, last class first. If path != 0, it receives the e_j of an optimal path.
  ll V(const std::vector<ll> &lambda, std::vector<ll> *path = nullptr) const {
    const int r = cls.size();
    REQUIRE((int)lambda.size() == r && budget >= 0);
    auto root = [](ll v) { ll s = (ll)std::sqrt((double)v); while (s * s > v) s--; while ((s + 1) * (s + 1) <= v) s++; return s; };
    struct Table {                                        // states (x,y) after class j with a term <= budget
      ll x0, x1, y1; std::vector<ll> v;                   // x0 <= x <= x1, |y| <= y1
      ll &at(ll x, ll y) { return v[(x - x0) * (2 * y1 + 1) + y + y1]; }
    };
    std::vector<Table> tab(r);
    auto best_step = [&](int j, ll x, ll y, ll *bx, ll *by) -> ll {              // least cost of the classes j, ..., r-1 from the state (x,y)
      if (j == r) return 0;
      const Class &z = cls[j];
      Table &t = tab[j];
      ll best = NO_PATH;
      ll p = x >= t.x0 ? 0 : (t.x0 - x + z.a - 1) / z.a;
      for (; p <= z.m && x + z.a * p <= t.x1; p++) {
        ll q = -p;                                        // q = p mod 2, |q| <= p; skip the values with y + c q < -y1
        if (z.c && y + z.c * q < -t.y1) q += 2 * ((-t.y1 - (y + z.c * q) + 2 * z.c - 1) / (2 * z.c));
        const ll *row = &t.at(x + z.a * p, 0);
        if (!z.c) { if (std::llabs(y) <= t.y1 && row[y] < best) { best = row[y]; if (bx) *bx = x + z.a * p, *by = y; } continue; }
        for (; q <= p && y + z.c * q <= t.y1; q += 2)
          if (row[y + z.c * q] < best) { best = row[y + z.c * q]; if (bx) *bx = x + z.a * p, *by = y + z.c * q; }
      }
      return best;
    };
    for (int j = r - 1; j >= 0; j--) {
      Table &t = tab[j];
      const ll e = root(budget / ds[j]);
      t.x0 = std::max(0LL, (X[j] - e) / 4 - 1); t.x1 = std::min(X[j], (X[j] + e) / 4 + 1);
      t.y1 = dt[j] ? std::min(X[j], root(budget / (16 * dt[j]))) : 0;
      REQUIRE(t.x0 <= t.x1 && t.x1 - t.x0 < 100000 && t.y1 < 100000);
      t.v.assign((t.x1 - t.x0 + 1) * (2 * t.y1 + 1), NO_PATH);
      ll gx = 0, gy = 0;                                  // reachable states have x = 0 mod gx and y = 0 mod gy
      for (int i = 0; i <= j; i++) { gx = std::gcd(gx, cls[i].a); gy = std::gcd(gy, cls[i].c); }
      for (ll x = (t.x0 + gx - 1) / gx * gx; x <= t.x1; x += gx) for (ll y = gy ? -(t.y1 / gy) * gy : 0; y <= t.y1; y += gy ? gy : 1) {
        const ll d = 4 * x - X[j];
        const Int term = (Int)ds[j] * d * d + (Int)16 * dt[j] * y * y;
        if (term > budget) continue;
        const ll next = best_step(j + 1, x, y, nullptr, nullptr);
        if (next == NO_PATH) continue;
        const Int v = next + term + (Int)lambda[j] * d;
        REQUIRE(v < ((Int)1 << 58) && v > -((Int)1 << 58));
        t.at(x, y) = (ll)v;
      }
    }
    ll x = 0, y = 0;
    const ll result = best_step(0, 0, 0, nullptr, nullptr);
    if (path && result != NO_PATH) {
      path->clear();
      for (int j = 0; j < r; j++) { ll bx = 0, by = 0; best_step(j, x, y, &bx, &by); x = bx; y = by; path->push_back(4 * x - X[j]); }
    }
    return result;
  }
};
