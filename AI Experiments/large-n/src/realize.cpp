// realize n weights mu8 M0 use.txt which arrangement.txt out.bin threads     explicit fence from an arrangement (arrange.py)
// out.bin: for every piece n cells (int32 x, int32 y), pieces in the order of the walk.
#include "profile.h"
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
struct Use { std::vector<Option> opt; std::vector<int> use; };
struct Seg { ll upto; ll first, step; int k, s; ll x0, y0; ll vx, vy; };   // pieces ... < upto of the pool: slot = first + step*i, start = (x0,y0) + i (vx,vy)
struct Pool { std::vector<Seg> seg; std::atomic<ll> next{0}; ll total = 0; };
struct Group { std::vector<ll> upto; std::atomic<ll> next{0}; };
int main(int ac, char **av) {
  REQUIRE(ac >= 10);
  const int n = atoi(av[1]), NT = atoi(av[9]); static Weights w; w.load(av[2], n, atoll(av[3]), atoll(av[4]));
  std::vector<Use> U; std::unordered_map<std::string, int> id;
  { std::ifstream f(av[5]); std::string l; int m = 0; while (std::getline(f, l)) { if (l[0] == 'M') m++; if (l[0] != 'U' || m != atoi(av[6])) continue;
      std::istringstream s(l.substr(2)); Use u; ll c0; int k; s >> c0 >> k; u.opt.resize(k); for (auto &o : u.opt) s >> o.a >> o.c >> o.D >> o.B >> o.d; std::string c; s >> c; int j; ll q; while (s >> j >> q) u.use.push_back(j);
      id[std::string((const char *)u.opt.data(), k * sizeof(Option))] = U.size(); U.push_back(u); } }
  std::map<std::vector<int>, Group> G; std::map<std::array<int, 3>, Pool> P;
  auto rot = [](ll &x, ll &y, int k) { for (int t = 0; t < k; t++) { ll z = x; x = -y; y = z; } };
  ll x = 0, y = 1, slot = 0;
  { std::ifstream f(av[7]); std::string l, t; while (std::getline(f, l)) { std::istringstream s(l); s >> t;
      if (t == "A") { std::vector<int> key; std::string c; int T; s >> T; key.push_back(T); while (s >> c && c != ":") key.push_back(atoi(c.c_str())); Group &g = G[key]; ll q, sum = 0; while (s >> q) g.upto.push_back(sum += q); }
      auto add = [&](int k, int sg, int a, int c, int code, ll m, ll first, ll step, ll sx, ll sy, ll vx, ll vy) { Pool &p = P[{a, c, code}]; p.total += m; p.seg.push_back({p.total, first, step, k, sg, sx, sy, vx, vy}); };
      if (t == "R") { int k, sg, a, c, code; ll m; s >> k >> sg >> a >> c >> code >> m; ll vx = a, vy = sg * c; rot(vx, vy, k); add(k, sg, a, c, code, m, slot, 1, x, y, vx, vy); x += m * vx; y += m * vy; slot += m; }
      if (t == "Q") { int k, sg, a, c, code, a2, c2, code2; ll m; s >> k >> sg >> a >> c >> code >> a2 >> c2 >> code2 >> m; ll vx = a, vy = sg * c, ux = a2, uy = sg * c2; rot(vx, vy, k); rot(ux, uy, k);
        add(k, sg, a, c, code, m, slot, 2, x, y, vx + ux, vy + uy); add(k, sg, a2, c2, code2, m, slot + 1, 2, x + vx, y + vy, vx + ux, vy + uy); x += m * (vx + ux); y += m * (vy + uy); slot += 2 * m; }
      if (t == "C") { int k, a, c; s >> k >> a >> c; REQUIRE(a == c); ll vx = a, vy = c; rot(vx, vy, k); add(k, 1, a, c, -1, 1, slot, 1, x, y, vx, vy); x += vx; y += vy; slot++; } } }
  REQUIRE(x == 0 && y == 1);
  const size_t bytes = (size_t)slot * n * 8; int fd = open(av[8], O_RDWR | O_CREAT | O_TRUNC, 0644); REQUIRE(fd >= 0 && ftruncate(fd, bytes) == 0);
  int32_t *out = (int32_t *)mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0); REQUIRE(out != MAP_FAILED);
  Shared sh; std::vector<std::thread> th; std::atomic<ll> pieces{0};
  for (int t = 0; t < NT; t++) th.emplace_back([&] {
    Evaluator E(w); std::string key; std::vector<int> q; std::vector<Placement> pl;
    auto f = [&](const uint32_t *row, int W, int H) {
      E.run(row); const std::vector<Option> abs = E.opt; const int16_t b = abs[0].d;
      for (auto &p : E.opt) p.d = (int16_t)(p.d - b);
      key.assign((const char *)E.opt.data(), E.opt.size() * sizeof(Option));
      const int T = id.at(key); q.assign(1, T); pl.clear();
      for (int j : U[T].use) { pl.push_back(place(row, W, H, E.o, abs[j], n, E.cand)); q.push_back(pl.back().p.code()); }
      Group &g = G.at(q); const ll z = g.next++; size_t c = 0; while (c < g.upto.size() && z >= g.upto[c]) c++;
      REQUIRE(c < g.upto.size());
      const Option &o = abs[U[T].use[c]]; Placement &p = pl[c];
      Pool &po = P.at({o.a, o.c, o.D == 1 ? -1 : p.p.code()}); const ll i = po.next++; REQUIRE(i < po.total);
      auto it = std::upper_bound(po.seg.begin(), po.seg.end(), i, [](ll v, const Seg &s) { return v < s.upto; });
      const Seg &s = *it; const ll r = i - (it == po.seg.begin() ? 0 : (it - 1)->upto), at = s.first + s.step * r;
      const bool flip = o.D == 0 && o.c && (p.vy > 0) != (s.s > 0);
      int32_t *dst = out + at * n * 2;
      for (int k = 0; k < n; k++) { ll X = p.c.x[k], Y = p.c.y[k]; if (flip) { X = p.vx - X; Y = Y - p.vy; } rot(X, Y, s.k); X += s.x0 + r * s.vx; Y += s.y0 + r * s.vy; REQUIRE((X & 1) && (Y & 1)); dst[2 * k] = (int32_t)((X - 1) >> 1); dst[2 * k + 1] = (int32_t)((Y - 1) >> 1); }
      pieces++;
    };
    auto r = std::make_unique<Redelmeier<decltype(f)>>(n, split_depth(n), 1, 0, sh, f); r->run();
  });
  for (auto &t : th) t.join();
  REQUIRE(pieces == slot); for (auto &[k, p] : P) REQUIRE(p.next == p.total);
  munmap(out, bytes); close(fd); printf("written: %lld pieces\n", slot);
}
