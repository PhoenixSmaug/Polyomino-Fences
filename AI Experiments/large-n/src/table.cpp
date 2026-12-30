// table n weights.txt mu8 M0(1/8 cells) out threads [parts first last]
// One pass over all free n-ominoes. Writes the types (kept options with multiplicity) of parts first..last (default: all) to out.
// Format: "TABLE n parts first last mu8 M0 pieces base types" / "W a c w" ... / "T mult k  a c D B d ..." (d relative to the first option; base = sum of the first d) / "END"
#include "profile.h"
#include <chrono>
struct Hash { size_t operator()(const std::string &s) const { uint64_t h = 1469598103934665603ull; size_t i = 0;
  for (; i + 8 <= s.size(); i += 8) { uint64_t v; memcpy(&v, &s[i], 8); h = (h ^ v) * 0x9E3779B97F4A7C15ull; h ^= h >> 29; } for (; i < s.size(); i++) h = (h ^ (uint8_t)s[i]) * 1099511628211ull; return h ^ h >> 32; } };
struct Acc { std::unordered_map<std::string, ll, Hash> types; std::unordered_map<std::string, ll, Hash> prof; ll pieces = 0, base = 0; };
int main(int ac, char **av) {
  REQUIRE(ac >= 7);
  const int n = atoi(av[1]); REQUIRE(n >= 5 && n <= MAXN);
  static Weights w; w.load(av[2], n, atoll(av[3]), atoll(av[4]));
  const int NT = atoi(av[6]);
  const ll parts = ac > 7 ? atoll(av[7]) : 1, first = ac > 8 ? atoll(av[8]) : 0, last = ac > 9 ? atoll(av[9]) : parts - 1;
  REQUIRE(first >= 0 && first <= last && last < parts);
  Acc tot;
  auto t0 = std::chrono::steady_clock::now();
  for (ll part = first; part <= last; part++) {
    Shared sh; std::vector<Acc> acc(NT); std::vector<std::thread> th;
    for (int t = 0; t < NT; t++) th.emplace_back([&, t] {
      Acc &A = acc[t]; Evaluator E(w); std::string key, codes;
      auto f = [&](const uint32_t *row, int W, int H) {
        E.run(row);
        const int16_t b = E.opt[0].d;
        codes.clear(); for (auto &p : E.opt) { const int16_t c = p.D == 0 || p.D == 1 ? (int16_t)place(row, W, H, E.o, p, n, E.cand).p.code() : (int16_t)9999; codes.append((const char *)&c, 2); }
        for (auto &p : E.opt) p.d = (int16_t)(p.d - b);
        key.assign((const char *)E.opt.data(), E.opt.size() * sizeof(Option));
        A.types[key]++; key += codes; A.prof[key]++; A.pieces++; A.base += b;
      };
      auto r = std::make_unique<Redelmeier<decltype(f)>>(n, split_depth(n), parts, part, sh, f);
      r->run();
    });
    for (auto &x : th) x.join();
    for (auto &A : acc) { for (auto &[k, m] : A.types) tot.types[k] += m; for (auto &[k, m] : A.prof) tot.prof[k] += m; tot.pieces += A.pieces; tot.base += A.base; }
    if (parts > 1) { const double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); const ll k = part - first + 1, all = last - first + 1;
      printf("part %lld done, %lld/%lld, %.0f s, %.0f s left, %lld pieces\n", part, k, all, s, s / k * (all - k), tot.pieces); fflush(stdout); }
  }
  std::map<std::string, ll> sorted(tot.types.begin(), tot.types.end());
  const std::string tmp = std::string(av[5]) + ".tmp";
  FILE *f = fopen(tmp.c_str(), "w"); REQUIRE(f);
  fprintf(f, "TABLE %d %lld %lld %lld %lld %lld %lld %lld %zu\n", n, parts, first, last, w.mu8, w.M0, tot.pieces, tot.base, sorted.size());
  for (int a = 0; a <= 2 * n + 2; a++) for (int c = 0; c <= a && a + c <= 2 * n + 2; c++) fprintf(f, "W %d %d %lld\n", a, c, w.W[a][c]);
  for (auto &[k, m] : sorted) { const Option *o = (const Option *)k.data(); const size_t s = k.size() / sizeof(Option);
    fprintf(f, "T %lld %zu", m, s); for (size_t i = 0; i < s; i++) fprintf(f, "  %d %d %d %d %d", o[i].a, o[i].c, o[i].D, o[i].B, o[i].d); fputc('\n', f); }
  // "P t mult code ..." : mult pieces of type number t (0-based, order of the T lines) with these profile codes, one per kept option
  { std::map<std::string, int> num; for (auto &[k, m] : sorted) { const int z = num.size(); num[k] = z; }
    std::map<std::pair<int, std::string>, ll> P; for (auto &[k, m] : tot.prof) { const size_t s = k.size() / (sizeof(Option) + 2); P[{num.at(k.substr(0, s * sizeof(Option))), k.substr(s * sizeof(Option))}] = m; }
    FILE *g = fopen((std::string(av[5]) + ".prof").c_str(), "w"); REQUIRE(g); fprintf(g, "PROFILES %d %lld %lld %lld\n", n, parts, first, last);
    for (auto &[k, m] : P) { fprintf(g, "P %d %lld", k.first, m); const int16_t *c = (const int16_t *)k.second.data(); for (size_t i = 0; i < k.second.size() / 2; i++) fprintf(g, " %04d", c[i]); fputc('\n', g); }
    fprintf(g, "END\n"); REQUIRE(fclose(g) == 0); }
  fprintf(f, "END\n"); REQUIRE(fclose(f) == 0); REQUIRE(rename(tmp.c_str(), av[5]) == 0);
  printf("n=%d parts %lld..%lld of %lld: pieces %lld types %zu\n", n, first, last, parts, tot.pieces, sorted.size());
}
