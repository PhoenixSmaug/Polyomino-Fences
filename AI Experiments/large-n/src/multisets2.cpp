// multisets2 T reference.txt out.txt width table [table ...]
//
// STEP 1 of the upper bound from a stored table (table.cpp) instead of a pass over the pieces; 256-bit integers with overflow checks.
// Derived from ../upper-bound/multisets.cpp; the part "core" is the same algorithm. Units as there:
//     64 F(M) = sum phi(v,w),  g(v) = sum_{w in L} phi(v,w),  H = sum_{w in L} g(w),  score(o) = (l+u) g(v) + H (8 d - mu64 D).  One cell = 64 H.
//
// WHY THE TABLE SUFFICES FOR EVERY REFERENCE L. In the table, an option o of a piece was dropped iff s0(o) < s0(b) - M0 for the best option b, where
// s0(o) = W(v) + d - mu8 D. With delta(v) = lambda g(v) - 8 H W(v) we have score(o) = 8 H s0(o) + delta(v), hence
//     score(b) - score(o) > 8 H M0 + delta(v_b) - delta(v_o) >= 8 H M0 - [ max_{all classes} delta - min_{classes in the table} delta ] =: SAFE(lambda).
// score(b) - score(o) is linear in lambda, so it exceeds SAFE = min(SAFE(lam1), SAFE(lam2)) in the whole core. If the budget is below SAFE, o cannot be
// used, and if SAFE >= 0 the best score of each piece is attained by an option of the table.
// OUTSIDE OF THE CORE [C-w, C+w]:  G <= C-w gives 64 F <= G^2/H, so 64 (F + sum Delta) <= (C-w)^2/H + 8 N dB, with |d| <= dB for all options.
// G >= C+w is impossible: at lambda = 2C each piece has 2C g(v) <= (best score) + 8H (dB + mu8 Dmax); the sum of the right sides must be < 2C (C+w).
#include "piece.h"
#include <boost/multiprecision/cpp_int.hpp>
#include <cmath>
#include <functional>
#include <set>
using namespace std;
typedef boost::multiprecision::checked_int256_t Int;
typedef pair<int, int> Class;
const Int NONE = -(Int(1) << 250);
int n;
Int g[MAXA][MAXA];
ll phi(ll a, ll c, ll a2, ll c2) { return max(a * (a2 + c2), (a + c) * a2); }
struct Opt { int a, c, D, B, d; };
struct Type { vector<Opt> opt; ll count; };

int main(int argc, char **argv) {
  REQUIRE(argc >= 6);
  const Int T(argv[1]);
  const double width_cells = atof(argv[4]);
  // tables: the same weights, together all parts exactly once
  ll mu8 = 0, M0 = 0, parts = 0, N = 0, total = 0; Int base_d = 0; set<ll> have; map<Class, ll> W; map<vector<array<int, 5>>, ll> merged;
  for (int i = 5; i < argc; i++) {
    ifstream f(argv[i]); string w; ll n1, p, a, b, m1, M1, pc, bs, k; REQUIRE(bool(f >> w >> n1 >> p >> a >> b >> m1 >> M1 >> pc >> bs >> k) && w == "TABLE");
    if (i == 5) { n = (int)n1; parts = p; mu8 = m1; M0 = M1; REQUIRE(n >= 5 && n <= MAXN); }
    REQUIRE(n1 == n && p == parts && m1 == mu8 && M1 == M0);
    for (ll q = a; q <= b; q++) REQUIRE(have.insert(q).second);
    N += pc; base_d += bs; ll types_here = 0; bool end = false;
    while (f >> w) {
      REQUIRE(!end);
      if (w == "W") { ll x, y, z; REQUIRE(bool(f >> x >> y >> z)); if (i == 5) W[{(int)x, (int)y}] = z; else REQUIRE(W.at({(int)x, (int)y}) == z); }
      else if (w == "T") { ll m, s; REQUIRE(bool(f >> m >> s) && s > 0); vector<array<int, 5>> v(s); for (auto &o : v) for (int &z : o) REQUIRE(bool(f >> z)); merged[v] += m; total += m; types_here++; }
      else { REQUIRE(w == "END"); end = true; }
    }
    REQUIRE(end && types_here == k);
  }
  REQUIRE((ll)have.size() == parts && *have.begin() == 0 && *have.rbegin() == parts - 1 && total == N);
  static const map<int, ll> FREE{{5, 12}, {6, 35}, {7, 108}, {8, 369}, {9, 1285}, {10, 4655}, {11, 17073}, {12, 63600}, {13, 238591}, {14, 901971}, {15, 3426576},
    {16, 13079255}, {17, 50107909}, {18, 192622052}, {19, 742624232}, {20, 2870671950}, {21, 11123060678}, {22, 43191857688}, {23, 168047007728}, {24, 654999700403}, {25, 2557227044764}, {26, 9999088822075}};
  REQUIRE(FREE.at(n) == N);
  vector<Type> types; set<Class> kept;
  for (auto &[k, m] : merged) { Type t; t.count = m; for (auto &o : k) { t.opt.push_back({o[0], o[1], o[2], o[3], o[4]}); kept.insert({o[0], o[1]}); } types.push_back(t); }

  vector<pair<Class, ll>> L;
  { ifstream f(argv[2]); string line; getline(f, line); istringstream s(line); ll d, a, c, m; s >> d;
    while (s >> a >> c >> m) { REQUIRE(a < MAXA && c <= a && c >= 0 && m > 0); L.push_back({{(int)a, (int)c}, m}); } }
  REQUIRE(!L.empty());
  for (int a = 0; a < MAXA; a++) for (int c = 0; c <= a; c++) for (auto &[w, m] : L) g[a][c] += Int(m) * phi(a, c, w.first, w.second);
  Int H = 0;
  for (auto &[w, m] : L) H += m * g[w.first][w.second];
  // "0 0 s" in the reference: L is a multiset scaled by s, so G is close to C = H/s. (0,0) adds nothing to g and H; any C is valid.
  ll scale = 1; for (auto &[w, m] : L) if (w.first == 0) scale = m;
  const Int C = H / scale;
  const Int CELL = 64 * H, EIGHTH = 8 * H, GOAL = CELL * T;
  auto cells = [&](const Int &v) { return v.convert_to<double>() / CELL.convert_to<double>(); };       // for output only
  // The multiplier of sum D may be chosen for every interval: mu = mu64/64 cells. Compared with mu8 (used in the table), a difference
  // score(b) - score(o) changes by at most H |mu64 - 8 mu8| 2 Dmax, which is subtracted from SAFE.
  ll mu64 = 8 * mu8;
  auto score = [&](const Opt &o, const Int &lambda) -> Int { return lambda * g[o.a][o.c] + H * (8 * o.d - mu64 * o.D); };
  // width 0: the smallest core for which the bounds outside work (width influences only the running time)
  const double h_ = H.convert_to<double>(), dev = 4.4 * (double)N * (2 * Weights::dB(n) + mu8 * (2 * n + 4)) + 2 * fabs((C * C / H).convert_to<double>() - 64 * T.convert_to<double>());
  const Int w = width_cells > 0 ? Int(sqrt(64.0 * h_ * width_cells)) : Int(dev) * scale;
  REQUIRE(w > 0 && w < C / 2);
  const Int lam1 = 2 * (C - w), lam2 = 2 * (C + w);

  Int SAFE = Int(1) << 250;
  for (const Int &lam : {lam1, lam2}) {
    Int hi = NONE, lo = -NONE;
    for (int a = 0; a <= 2 * n + 2; a++) for (int c = 0; c <= a && a + c <= 2 * n + 2; c++) {
      const Int delta = lam * g[a][c] - EIGHTH * W.at({a, c});
      hi = max(hi, delta); if (kept.count({a, c})) lo = min(lo, delta);
    }
    SAFE = min<Int>(SAFE, EIGHTH * M0 - (hi - lo));
  }
  REQUIRE(SAFE > 0);
  const ll dB = Weights::dB(n), Dmax = 2 * n + 4;
  REQUIRE((C - w) * (C - w) + 8 * Int(N) * dB * H < 64 * T * H);     // lower outer part
  { Int top = EIGHTH * base_d; for (auto &t : types) { Int b = NONE; for (auto &o : t.opt) b = max(b, score(o, 2 * C)); top += t.count * b; }
    REQUIRE(top + EIGHTH * Int(N) * (dB + mu8 * Dmax) < 2 * C * (C + w)); }
  printf("n=%d T=%s: %lld pieces, %zu types; dropped options are worse by more than %.0f cells\n", n, T.str().c_str(), N, types.size(), cells(SAFE)); fflush(stdout);
  // ---------------- the core: bisect until the intervals are short, then list all selections within the budget
  // USE=file: also write, for every multiset, how the types are used (not needed for the bound, only for constructions)
  const char *use_file = getenv("USE");
  map<vector<pair<Class, ll>>, vector<map<int, ll>>> found_use;                 // per type: option index -> count
  map<vector<pair<Class, ll>>, Int> found;                // multiset -> largest sum of d
  // [l,u] is short enough if the chord loses at most 1/50 cell or 1/200 of the slack (only speed)
  size_t unsafe = 0, leaves = 0, max_states = 0;
  double max_budget = 0, max_tie = 0;

  struct Choice { Int price; Opt o; int index; };
  struct Item { int type; ll count; vector<Choice> choice; };       // a type with more than one affordable option; choice[0] has price 0
  struct State {                                          // changes compared with "every piece takes its option of price 0"
    map<Class, int> change; int D = 0, B = 0;
    bool operator<(const State &s) const { return tie(D, B, change) < tie(s.D, s.B, s.change); }
  };
  struct Info { Int price; ll d; vector<array<ll, 4>> trace; };   // trace: (type, from option, to option, number)

  auto list_selections = [&](Int l, Int u, const vector<Int> &best, Int budget) {
    const Int lambda = l + u;
    vector<Item> items;
    vector<map<int, ll>> start_use;
    map<Class, ll> ref;                                   // class counts, sums of D, B, d if every piece takes its best option
    ll D0 = 0, B0 = 0; Int d0 = base_d;
    for (size_t i = 0; i < types.size(); i++) {
      Item it{(int)i, types[i].count, {}};
      for (auto &o : types[i].opt) { Int price = best[i] - score(o, lambda); if (price <= budget) it.choice.push_back({price, o, (int)(&o - &types[i].opt[0])}); }
      stable_sort(it.choice.begin(), it.choice.end(), [](const Choice &p, const Choice &q) { return p.price < q.price; });
      const Opt &f = it.choice[0].o;
      if (use_file) start_use.push_back({{it.choice[0].index, it.count}});
      ref[{f.a, f.c}] += it.count; D0 += it.count * f.D; B0 = (B0 + it.count * f.B) & 1; d0 += Int(it.count) * f.d;
      if (it.choice.size() > 1) items.push_back(it);
    }
    sort(items.begin(), items.end(), [](const Item &p, const Item &q) { return p.choice.size() < q.choice.size(); });

    // Ties. Many types may have the same two affordable options u, v (classes) with equal D and B and nearly equal prices. Such types are taken out of the
    // dynamic program: for a net number x of exchanges u -> v the least price (= largest sum of d) uses the x cheapest exchanges in one direction only,
    // since all prices are >= 0 and an exchange back and forth can be left out. price[] and d[] are the prefix sums of the sorted exchanges.
    struct Tie { Class u, v; struct Step { Int price; ll d; int type, from, to; ll count; }; vector<Step> way[2]; };   // way[0]: u -> v, way[1]: v -> u
    vector<Tie> ties;
    { map<pair<Class, Class>, vector<int>> group;
      for (size_t i = 0; i < items.size(); i++) if (items[i].choice.size() == 2) {
        const Opt &p = items[i].choice[0].o, &q = items[i].choice[1].o; Class u(p.a, p.c), v(q.a, q.c);
        if (p.D == q.D && p.B == q.B && u != v) group[{min(u, v), max(u, v)}].push_back(i);
      }
      vector<char> out(items.size(), 0);
      for (auto &[uv, list] : group) {
        Tie t{uv.first, uv.second, {}};
        for (int i : list) { const Choice &p = items[i].choice[0], &q = items[i].choice[1]; t.way[Class(p.o.a, p.o.c) == t.u ? 0 : 1].push_back({q.price, q.o.d - p.o.d, items[i].type, p.index, q.index, items[i].count}); }
        double size = 1;
        for (auto &w : t.way) {
          sort(w.begin(), w.end(), [](auto &a, auto &b) { return a.price < b.price; });
          Int p = 0; for (auto &z : w) { Int k = z.price == 0 ? Int(z.count) : min<Int>(z.count, (budget - p) / z.price); size += k.convert_to<double>(); p += k * z.price; if (k < z.count) break; }
        }
        if (size > 30) { ties.push_back(t); for (int i : list) out[i] = 1; max_tie = max(max_tie, size); }
      }
      size_t k = 0;
      for (size_t i = 0; i < items.size(); i++) if (!out[i]) items[k++] = items[i];
      items.resize(k); }
    const int K = items.size();

    // rest[i][D][B]: lower bound for the total price of a change (D,B) of (sum D, sum B) made by items i, i+1, ..., K-1.
    // Relaxation: every exchange may be used any number of times. Sums of D are kept in [-R,R]: the steps are at most 20 in absolute value,
    // so the steps of any solution with |total| <= R-20 can be ordered such that no partial sum leaves [-R,R].
    const int R = 70;
    const Int INF = Int(1) << 250;
    typedef vector<array<Int, 2>> Table;
    vector<Table> rest(K + 1, Table(2 * R + 1, {INF, INF}));
    map<pair<int, int>, Int> step;                        // cheapest exchange with a given change (D,B)
    for (auto &t : rest) t[R][0] = 0;
    for (int i = K - 1; i >= 0; i--) {
      const Opt &f = items[i].choice[0].o;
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
      return llabs(need) > R - 20 ? Int(0) : rest[i][need + R][(B0 + B) & 1];
    };
    if (completion(0, 0, 0) > budget) return;

    // Equal changes, sum D and sum B mean equal F(M): only the state with the largest d is needed, and it has the smallest price.
    map<State, Info> states;
    states[State()] = {0, 0, {}};
    for (int i = 0; i < K; i++) {
      const Opt &f = items[i].choice[0].o;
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
          if (it == next.end() || it->second.d < d) { next[s2] = {price, d, {}}; if (use_file) { auto &t = next[s2].trace; t = info.trace; t.push_back({items[i].type, items[i].choice[0].index, ch.index, 1}); } }
        }
        for (auto &[s, info] : next) reached[s] = info;
        frontier.swap(next);
        if (reached.size() >= 6000000) { fprintf(stderr, "states: item %d of %d, copy %lld\n", i, K, copy); }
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
      Int F64 = 0;
      for (auto &[v, p] : count) for (auto &[u2, q] : count) F64 += Int(p) * q * phi(v.first, v.second, u2.first, u2.second);
      auto accept = [&](const map<Class, ll> &cnt, const Int &d, const vector<array<ll, 4>> &extra) {
        vector<pair<Class, ll>> M;
        for (auto &[c, k] : cnt) { REQUIRE(k >= 0); if (k && c.first) M.push_back({c, k}); }
        auto it = found.find(M);
        if (it == found.end() || it->second < d) {
          found[M] = d;
          if (use_file) { auto u = start_use; auto use = [&](auto &t) { if ((u[t[0]][t[1]] -= t[3]) == 0) u[t[0]].erase(t[1]); u[t[0]][t[2]] += t[3]; }; for (auto &t : info.trace) use(t); for (auto &t : extra) use(t); found_use[M] = u; }
        }
      };
      // all numbers of tie exchanges within the budget; F is updated exactly: 64 F(M + x(v-u)) = 64 F(M) + 2x (g_M(v) - g_M(u)) + x^2 (phi(u,u)+phi(v,v)-2phi(u,v))
      function<void(size_t, const map<Class, ll> &, const Int &, const Int &, const Int &, const vector<array<ll, 4>> &)> rec =
          [&](size_t k, const map<Class, ll> &cnt, const Int &F, const Int &d, const Int &price, const vector<array<ll, 4>> &extra) {
        if (k == ties.size()) { if (F + 8 * d >= 64 * T) accept(cnt, d, extra); return; }
        const Tie &t = ties[k]; const bool last = k + 1 == ties.size();
        rec(k + 1, cnt, F, d, price, extra);                                                            // x = 0
        for (int side = 0; side < 2; side++) {
          const Class u = side ? t.v : t.u, v = side ? t.u : t.v;
          Int lin = 0; for (auto &[c, m] : cnt) lin += Int(m) * (phi(v.first, v.second, c.first, c.second) - phi(u.first, u.second, c.first, c.second));
          const ll sq = phi(u.first, u.second, u.first, u.second) + phi(v.first, v.second, v.first, v.second) - 2 * phi(u.first, u.second, v.first, v.second);
          Int p = price, dd = d; ll x = 0; bool stop = false; vector<array<ll, 4>> ex = extra;
          for (auto &z : t.way[side]) {
            ex.push_back({z.type, z.from, z.to, 0});
            for (ll i = 0; i < z.count; i++) {
              p += z.price; if (p > budget) { stop = true; break; }
              x++; dd += z.d; ex.back()[3]++;
              const Int F2 = F + 2 * Int(x) * lin + Int(x) * x * sq;
              if (last && F2 + 8 * dd < 64 * T) continue;
              map<Class, ll> c2 = cnt; c2[u] -= x; c2[v] += x;
              rec(k + 1, c2, F2, dd, p, ex);
            }
            if (stop) break;
          }
        }
      };
      rec(0, count, F64, d0 + info.d, info.price, {});
    }
  };

  // Least total price (for lambda = l+u) of a change that leads from the best options to sum D = 4 and sum B even; a lower bound, since every exchange may be
  // used any number of times. Same relaxation and same range argument as for the table rest[] in list_selections. No selection within budget exists if it exceeds the budget.
  auto repair = [&](const Int &lambda, const vector<Int> &best) -> Int {
    const int R = 70; const Int INF = Int(1) << 250;
    map<pair<int, int>, Int> step; Int D0 = 0; ll B0 = 0;
    for (size_t i = 0; i < types.size(); i++) {
      const Opt *f = nullptr; for (auto &o : types[i].opt) if (!f && score(o, lambda) == best[i]) f = &o;
      D0 += Int(types[i].count) * f->D; B0 = (B0 + types[i].count * f->B) & 1;
      for (auto &o : types[i].opt) { const pair<int, int> e(o.D - f->D, o.B ^ f->B); if (e == make_pair(0, 0) || abs(e.first) > 20) continue; const Int p = best[i] - score(o, lambda); auto [it, nw] = step.try_emplace(e, p); if (!nw && p < it->second) it->second = p; }
    }
    // exchanges with |change of D| > 20 were left out: they must be too expensive
    Int big = INF; for (size_t i = 0; i < types.size(); i++) { const Opt *f = nullptr; for (auto &o : types[i].opt) if (!f && score(o, lambda) == best[i]) f = &o; for (auto &o : types[i].opt) if (abs(o.D - f->D) > 20) big = min<Int>(big, best[i] - score(o, lambda)); }
    const Int need = 4 - D0; if (abs(need) > R - 20) return 0;
    vector<array<Int, 2>> t(2 * R + 1, {INF, INF}); t[R][0] = 0;
    for (bool changed = true; changed;) { changed = false;
      for (int D = 0; D <= 2 * R; D++) for (int B = 0; B < 2; B++) if (t[D][B] < INF) for (auto &[e, price] : step) { const int D2 = D + e.first; if (D2 < 0 || D2 > 2 * R) continue; Int &z = t[D2][B ^ e.second]; if (t[D][B] + price < z) { z = t[D][B] + price; changed = true; } } }
    return min<Int>(big, t[R + need.convert_to<int>()][B0]);
  };

  function<void(Int, Int)> search = [&](Int l, Int u) {
    vector<Int> best;
    // mu: least value with sum D of the best options <= 4 (minimum of a convex function; any value is valid)
    { ll lo = 8 * mu8 - 4096, hi = 8 * mu8 + 4096;
      while (hi - lo > 1) {
        mu64 = (lo + hi) / 2; Int sumD = 0;
        for (auto &t : types) { Int b = NONE; int D = 0; for (auto &o : t.opt) { const Int z = score(o, l + u); if (z > b) { b = z; D = o.D; } } sumD += Int(t.count) * D; }
        if (sumD <= 4) hi = mu64; else lo = mu64;
      }
      mu64 = hi; }
    const Int safe = SAFE - H * (llabs(mu64 - 8 * mu8) * 2 * Dmax);
    REQUIRE(safe > 0);
    Int bound = -l * u + 4 * H * mu64 + EIGHTH * base_d;
    for (auto &t : types) {
      Int b = NONE;
      for (auto &o : t.opt) b = max(b, score(o, l + u));
      best.push_back(b); bound += t.count * b;
    }
    const Int budget = bound - GOAL;
    if (budget < 0) return;                               // nothing in [l,u] reaches T
    const Int slack = budget - repair(l + u, best);         // what is left after the unavoidable change of (sum D, sum B)
    if (getenv("ESTIMATE")) { printf("ESTIMATE %s\n", Int(T + slack / CELL).str().c_str()); exit(0); }          // approximate maximum, only used to choose T
    if (slack < 0 && budget < safe) return;                // budget < safe: dropped options cannot be used for a cheaper repair
    if (slack < 0) unsafe++;                               // too wide for this argument: split the interval further
    if ((u - l) * (u - l) > 4 * max<Int>(CELL / 50, slack / 200)) { Int m = (l + u) / 2; search(l, m); search(m, u); return; }
    REQUIRE(budget < safe);                               // dropped options cannot be afforded here
    leaves++; max_budget = max(max_budget, cells(budget));
    if (getenv("VERB")) { Int gsum = 0; ll sd = 0; for (size_t i = 0; i < types.size(); i++) for (auto &o : types[i].opt) if (score(o, l + u) == best[i]) { gsum += types[i].count * g[o.a][o.c]; sd += types[i].count * o.D; break; } fprintf(stderr, "interval: (l-H)/H %.3e, (u-H)/H %.3e, G/H-1 of the best options %.3e, mu %.3f, sum D %lld, budget %.2f cells\n", ((l - C).convert_to<double>()) / C.convert_to<double>(), ((u - C).convert_to<double>()) / C.convert_to<double>(), (gsum - C).convert_to<double>() / C.convert_to<double>(), mu64 / 64., sd, cells(budget)); if (atoi(getenv("VERB")) > 1) return; }
    list_selections(l, u, best, budget);
  };
  if (getenv("ESTIMATE")) search(C, C); else search(C - w, C + w);

  printf("%zu short intervals, largest budget %.1f cells, at most %zu states, %.0f tie exchanges; %zu multisets\n", leaves, max_budget, max_states, max_tie, found.size());
  if (use_file) {                                       // "M line" / "U mult k  a c D B d ... : index count ..." per type
    ofstream f(use_file);
    for (auto &[M, u] : found_use) {
      f << "M " << found[M].str(); for (auto &[c, m] : M) f << " " << c.first << " " << c.second << " " << m;
      f << "\n";
      for (size_t i = 0; i < types.size(); i++) { f << "U " << types[i].count << " " << types[i].opt.size(); for (auto &o : types[i].opt) f << "  " << o.a << " " << o.c << " " << o.D << " " << o.B << " " << o.d; f << " :"; for (auto &[j, m] : u[i]) f << " " << j << " " << m; f << "\n"; }
    }
    f << "END\n";
  }
  if (unsafe) printf("%zu intervals had a negative slack but a budget above the margin of the table and were split further\n", unsafe);
  vector<string> lines;
  for (auto &[M, d] : found) {
    string s = d.str();
    for (auto &[c, m] : M) s += " " + to_string(c.first) + " " + to_string(c.second) + " " + to_string(m);
    lines.push_back(s);
  }
  sort(lines.begin(), lines.end());
  ofstream f(argv[3]);
  for (auto &s : lines) f << s << "\n";
  f << "DONE " << lines.size() << "\n";
  f.close();
  REQUIRE(bool(f));
}
