// Streaming enumeration of all free n-ominoes (n <= 26) and fast evaluation of their options.
// Options as in the paper (optimal-fences.tex, Section 2): ordered pairs of outer boundary edges, class (a,c) doubled, D, B, d = 8 Delta.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
#include <immintrin.h>
typedef long long ll;
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "REQUIREMENT FAILED: %s (%s:%d)\n", #x, __FILE__, __LINE__); exit(3); } } while (0)
const int MAXN = 26, MAXA = 2 * MAXN + 4, MAXE = 2 * MAXN + 4;

struct Option { int16_t a, c, D, B, d; };
inline auto tup(const Option &o) { return std::make_tuple(o.a, o.c, o.D, o.B, o.d); }
inline bool operator<(const Option &p, const Option &q) { return tup(p) < tup(q); }
inline bool operator==(const Option &p, const Option &q) { return tup(p) == tup(q); }

// ---- weights: s0(o) = W[a][c] + d - mu8 D, unit 1/8 cell. Any table is valid; it decides which options are dropped.
struct Weights {
  int n = 0; ll mu8 = 19, M0 = 0;           // M0: options with s0 < best - M0 are dropped (unit 1/8 cell)
  ll W[MAXA][MAXA] = {};                      // symmetric, W[a][c] = W[c][a]
  int32_t q[MAXA][MAXA]; int sh = 0; ll slack = 0;
  // |d| <= dB: the closed curve (boundary part, two half edges, segment v) has length <= (2n+2)+(n+1), so by the isoperimetric inequality for
  // closed curves with winding numbers |Delta| <= (3n+3)^2/(4 pi) and |d| = 8|Delta| < 0.64 (3n+3)^2.  |D| <= 2 + number of edges <= 2n+4.
  static ll dB(int n) { return (ll)(3 * n + 3) * (3 * n + 3) * 2 / 3 + 1; }
  void load(const char *file, int n_, ll mu, ll M) {
    n = n_; mu8 = mu; M0 = M;
    // "NORM p q  a c m  a c m ...": W(v) = floor(p/q sum m phi(v,(a,c))). phi(.,w) is a support function, so W is the floor of a convex even function H;
    // Evaluator uses this. (Without NORM: a table "a c W".)
    std::ifstream f(file); std::string t; ll num, den, a, c, m; REQUIRE(bool(f >> t >> num >> den) && t == "NORM" && num > 0 && den > 0);
    std::vector<std::array<ll, 3>> L; while (f >> a >> c >> m) { REQUIRE(a >= c && c >= 0 && m > 0); if (a) L.push_back({a, c, m}); }
    REQUIRE(f.eof() && !L.empty());
    for (ll x = 0; x < MAXA; x++) for (ll y = 0; y <= x; y++) { __int128 g = 0; for (auto &z : L) g += (__int128)z[2] * std::max(x * (z[0] + z[1]), (x + y) * z[0]); REQUIRE(g < ((__int128)1 << 90) && num < (1LL << 36)); g = g * num / den; REQUIRE(g < (1LL << 60)); W[x][y] = W[y][x] = (ll)g; }
    prepare();
  }
  void prepare() {
    ll top = 0;
    for (int a = 0; a <= 2 * n + 2; a++) for (int c = 0; c <= a; c++) if (a + c <= 2 * n + 2) { REQUIRE(W[a][c] < (1LL << 60)); top = std::max(top, W[a][c]); REQUIRE(a + c == 0 || W[a][c] > 0); }
    W[0][0] = 0;
    sh = 0; while ((top >> sh) >= (1LL << 30)) sh++;
    for (int a = 0; a < MAXA; a++) for (int c = 0; c < MAXA; c++) q[a][c] = (int32_t)std::min<ll>(W[a][c] >> sh, 1LL << 30);
    slack = 2 * (dB(n) + mu8 * (2 * n + 4));
    REQUIRE(M0 >= 0 && M0 < (1LL << 60));
  }
};

struct Outline { int len; int X[MAXE + 1], Y[MAXE + 1], dir[MAXE], K[MAXE + 1]; ll S[MAXE + 1]; int16_t mx[MAXE], my[MAXE]; };   // undoubled vertices; doubled midpoints
static const int DX[4] = {1, 0, -1, 0}, DY[4] = {0, 1, 0, -1};     // E N W S

// row[y+1] bit (x+1) = cell (x,y); row[0], row[h+1] are 0. Outer boundary clockwise (piece on the right).
inline void outline(const uint32_t *row, Outline &o) {
  auto cell = [&](int x, int y) { return row[y + 1] >> (x + 1) & 1u; };
  int x = __builtin_ctz(row[1]) - 1, y = 0;                          // leftmost cell of the lowest row; its bottom edge, going west
  x += 1; const int x0 = x, y0 = y; int dir = 2, len = 0, K = 0; ll S = 0;
  // cells right/left ahead of vertex (x,y) for direction d:  E: right (x,y-1), left (x,y); N: (x,y),(x-1,y); W: (x-1,y),(x-1,y-1); S: (x-1,y-1),(x,y-1)
  static const int RX[4] = {0, 0, -1, -1}, RY[4] = {-1, 0, 0, -1}, LX[4] = {0, -1, -1, 0}, LY[4] = {0, 0, -1, -1};
  do {
    REQUIRE(len < MAXE);
    o.X[len] = x; o.Y[len] = y; o.dir[len] = dir; o.K[len] = K; o.S[len] = S;
    o.mx[len] = (int16_t)(2 * x + DX[dir]); o.my[len] = (int16_t)(2 * y + DY[dir]);
    const int x2 = x + DX[dir], y2 = y + DY[dir];
    S += 4 * (x * y2 - y * x2);
    x = x2; y = y2; len++;
    if (!cell(x + RX[dir], y + RY[dir])) { dir = (dir + 3) & 3; K--; }
    else if (cell(x + LX[dir], y + LY[dir])) { dir = (dir + 1) & 3; K++; }
  } while (x != x0 || y != y0 || dir != 2);
  o.len = len; o.X[len] = x; o.Y[len] = y; o.K[len] = K; o.S[len] = S;
  REQUIRE(K == -4);
}
// option from in-edge i to out-edge j
inline Option option(const Outline &o, int i, int j) {
  const int vx = o.mx[j] - o.mx[i], vy = o.my[j] - o.my[i];
  auto half = [&](int k) { return 2 * (o.X[k] * o.Y[k + 1] - o.Y[k] * o.X[k + 1]); };
  ll d = o.S[j] + half(j) - o.S[i] - half(i) + (ll)o.mx[j] * o.my[i] - (ll)o.my[j] * o.mx[i];
  int D = 2 + o.K[j] - o.K[i];
  if (j < i) { d += o.S[o.len]; D += o.K[o.len]; }
  int a = std::abs(vx), c = std::abs(vy); if (a < c) std::swap(a, c);
  return {(int16_t)a, (int16_t)c, (int16_t)D, (int16_t)((j - i - 1) & 1), (int16_t)d};
}

// kept options of a piece: sorted by (a,c,D,B), largest d for equal (a,c,D,B), absolute d.
struct Evaluator {
  const Weights &w; Outline o;
  std::vector<Option> opt;
  struct Cand { int i, j; Option o; };
  std::vector<Cand> cand;                     // all edge pairs whose W is not far below the maximum (contains every pair of a kept option)
  explicit Evaluator(const Weights &w_) : w(w_) {}
  ll score(const Option &p) const { return w.W[p.a][p.c] + p.d - w.mu8 * p.D; }
  void run(const uint32_t *row) {
    outline(row, o);
    const int L = o.len;
    // H is convex, so for a fixed midpoint i the largest H(j - i) is attained at a vertex j of the convex hull of all midpoints. Such a vertex is extreme
    // in its column and in its row (ext). W = floor(H): if W(j - i) >= thr for some j, then W(e - i) >= thr for some e in ext.
    int lox[2 * MAXN + 4], hix[2 * MAXN + 4], loy[2 * MAXN + 4], hiy[2 * MAXN + 4], ex[MAXE], ey[MAXE], ne = 0; int32_t far[MAXE + 8];
    for (int i = 0; i < 2 * w.n + 3; i++) lox[i] = loy[i] = 999, hix[i] = hiy[i] = -999;
    for (int i = 0; i < L; i++) { const int x = o.mx[i], y = o.my[i]; lox[x] = std::min(lox[x], y); hix[x] = std::max(hix[x], y); loy[y] = std::min(loy[y], x); hiy[y] = std::max(hiy[y], x); }
    for (int i = 0; i < L; i++) { const int x = o.mx[i], y = o.my[i]; if ((y == lox[x] || y == hix[x]) && (x == loy[y] || x == hiy[y])) ex[ne] = x, ey[ne++] = y; }
    int32_t top = 0;
    {
      alignas(32) int32_t X[MAXE + 8], Y[MAXE + 8];
      for (int i = 0; i < L; i++) X[i] = o.mx[i], Y[i] = o.my[i];
      for (int i = L; i < ((L + 7) & ~7); i++) X[i] = X[0], Y[i] = Y[0];
      __m256i T = _mm256_setzero_si256();
      for (int i = 0; i < L; i += 8) {
        const __m256i x = _mm256_load_si256((const __m256i *)(X + i)), y = _mm256_load_si256((const __m256i *)(Y + i)); __m256i t = _mm256_setzero_si256();
        for (int j = 0; j < ne; j++) {
          const __m256i u = _mm256_abs_epi32(_mm256_sub_epi32(x, _mm256_set1_epi32(ex[j]))), v = _mm256_abs_epi32(_mm256_sub_epi32(y, _mm256_set1_epi32(ey[j])));
          t = _mm256_max_epi32(t, _mm256_i32gather_epi32(&w.q[0][0], _mm256_add_epi32(_mm256_mullo_epi32(u, _mm256_set1_epi32(MAXA)), v), 4));
        }
        _mm256_storeu_si256((__m256i *)(far + i), t); T = _mm256_max_epi32(T, t);
      }
      alignas(32) int32_t z[8]; _mm256_store_si256((__m256i *)z, T); for (int k = 0; k < 8; k++) top = std::max(top, z[k]);
    }
    const ll thr = ((ll)top << w.sh) - w.M0 - w.slack;                 // max W >= top << sh, best s0 >= max W - slack/2
    const ll tq = thr > 0 ? thr >> w.sh : 0;
    opt.clear(); cand.clear();
    if (thr <= 0) opt.push_back({0, 0, 0, 0, 0});                        // the null option
    int idx[MAXE], ni = 0;
    for (int i = 0; i < L; i++) if (far[i] >= tq) idx[ni++] = i;
    for (int p = 1; p < ni; p++) for (int r = 0; r < p; r++) {
      const int i = idx[p], j = idx[r];
      if (w.q[std::abs(o.mx[j] - o.mx[i])][std::abs(o.my[j] - o.my[i])] >= tq) { const Option u = option(o, i, j), v = option(o, j, i); opt.push_back(u); opt.push_back(v); cand.push_back({i, j, u}); cand.push_back({j, i, v}); }
    }
    std::sort(opt.begin(), opt.end());
    size_t k = 0;
    for (size_t i = 0; i < opt.size(); i++) {                             // equal (a,c,D,B): the last one has the largest d
      if (i + 1 < opt.size() && opt[i].a == opt[i + 1].a && opt[i].c == opt[i + 1].c && opt[i].D == opt[i + 1].D && opt[i].B == opt[i + 1].B) continue;
      opt[k++] = opt[i];
    }
    opt.resize(k);
    ll best = -(1LL << 62);
    for (auto &p : opt) best = std::max(best, score(p));
    k = 0;
    for (auto &p : opt) if (best - score(p) <= w.M0) opt[k++] = p;
    opt.resize(k);
  }
};

// ---- free polyominoes: Redelmeier's algorithm; a fixed polyomino is accepted iff it is the least of its images.
// The tree is cut at depth SPLIT; subtree number id belongs to part id % parts; threads take subtrees dynamically.
struct Shared { std::atomic<ll> tick{0}; };
template <class F> struct Redelmeier {
  int n, split; ll parts, part; Shared &sh; F &f;
  ll id = 0, mine = 0;
  static const int S = MAXN + 3, WID = 2 * S + 1;
  uint8_t seen[(MAXN + 3) * WID] = {};
  struct P { int8_t x, y; };
  P un[4 * MAXN + 8];
  uint32_t r[MAXN + 2] = {};
  uint64_t rows[MAXN + 2] = {};              // bit x+S, x in [-n,n]
  Redelmeier(int n_, int split_, ll parts_, ll part_, Shared &s, F &f_) : n(n_), split(std::min(split_, n_ - 1)), parts(parts_), part(part_), sh(s), f(f_) {}
  uint8_t &at(int x, int y) { return seen[y * WID + x + S]; }
  static uint32_t rev32(uint32_t v) { v = __builtin_bswap32(v); v = (v >> 4 & 0x0F0F0F0F) | (v & 0x0F0F0F0F) << 4; v = (v >> 2 & 0x33333333) | (v & 0x33333333) << 2; return (v >> 1 & 0x55555555) | (v & 0x55555555) << 1; }
  void leaf(int x0, int x1, int y1) {
    const int w = x1 - x0 + 1, h = y1 + 1;
    if (w < h) return;
    auto R = [&](int y) { return (uint32_t)(rows[y] >> (x0 + S)); };
    const int s = 32 - w;
    auto less = [&](auto g) { for (int y = 0; y < h; y++) { const uint32_t v = g(y), z = R(y); if (v != z) return v < z; } return false; };
    if (less([&](int y) { return R(h - 1 - y); }) || less([&](int y) { return rev32(R(y)) >> s; }) || less([&](int y) { return rev32(R(h - 1 - y)) >> s; })) return;
    if (w == h) {
      uint32_t t[MAXN + 2] = {};
      for (int y = 0; y < h; y++) for (uint32_t v = R(y); v; v &= v - 1) t[__builtin_ctz(v)] |= 1u << y;
      if (less([&](int y) { return t[y]; }) || less([&](int y) { return t[h - 1 - y]; }) || less([&](int y) { return rev32(t[y]) >> s; }) || less([&](int y) { return rev32(t[h - 1 - y]) >> s; })) return;
    }
    r[0] = 0; for (int y = 0; y < h; y++) r[y + 1] = R(y) << 1;
    r[h + 1] = 0;
    f(r, w, h);
  }
  void go(int from, int to, int k, int x0, int x1, int y1) {            // k cells are placed
    if (k == n - 1) {
      for (int i = from; i < to; i++) {
        const int x = un[i].x, y = un[i].y, a = std::min(x0, x), b = std::max(x1, x), t = std::max(y1, y);
        if (b - a < t) continue;
        rows[y] ^= 1ull << (x + S); leaf(a, b, t); rows[y] ^= 1ull << (x + S);
      }
      return;
    }
    for (int i = from; i < to; i++) {
      const int x = un[i].x, y = un[i].y;
      if (k == split - 1) { const ll z = id++; if (z % parts != part) continue; if (z / parts != mine) continue; mine = sh.tick++; }
      int z = to;
      auto add = [&](int p, int q) { if ((q > 0 || (q == 0 && p >= 0)) && !at(p, q)) { at(p, q) = 1; un[z++] = {(int8_t)p, (int8_t)q}; } };
      add(x + 1, y); add(x - 1, y); add(x, y + 1); if (y) add(x, y - 1);
      rows[y] ^= 1ull << (x + S);
      go(i + 1, z, k + 1, std::min(x0, x), std::max(x1, x), std::max(y1, y));
      rows[y] ^= 1ull << (x + S);
      while (z > to) { z--; at(un[z].x, un[z].y) = 0; }
    }
  }
  void run() { mine = sh.tick++; un[0] = {0, 0}; at(0, 0) = 1; go(0, 1, 0, 0, 0, 0); }
};
inline int split_depth(int n) { return std::max(3, std::min(12, n - 7)); }
