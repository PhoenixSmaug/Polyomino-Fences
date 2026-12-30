// verify2 n fence.bin [shape passes] [bands]      checks a fence cell by cell for n <= 25; memory bounded by the numbers of passes/bands
// fence.bin: per piece n cells (int32 x, int32 y). Same checks as ../lower-bound/verify.cpp:
//   1 every piece is 4-connected with n different cells; 2 pairwise incongruent, number = number of free n-ominoes; 3 no overlaps; 4 the fence is 4-connected;
//   5 area = size of the largest 8-connected component of free cells that is not the outside.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <map>
#include <numeric>
#include <sys/mman.h>
#include <sys/stat.h>
#include <vector>
using namespace std; typedef long long ll;
[[noreturn]] void invalid(const char *r, ll d) { printf("INVALID: %s (%lld)\n", r, d); exit(1); }
struct Run { ll from, to; ll comp; };
// components of runs, row by row
struct Sweep {
  bool diagonal; ll next = 1; vector<Run> prev; map<ll, ll> size; map<ll, char> outside; vector<ll> done; bool outside_done = false; vector<uint32_t> par;
  uint32_t find(uint32_t a) { while (par[a] != a) a = par[a] = par[par[a]]; return a; }
  void row(vector<Run> &cur, const vector<char> &out) {     // cur sorted; out[i]: run touches the outside
    const size_t p = prev.size(), c = cur.size(); par.resize(p + c); iota(par.begin(), par.end(), 0u);
    map<ll, uint32_t> first; for (size_t i = 0; i < p; i++) { auto [it, nw] = first.try_emplace(prev[i].comp, (uint32_t)i); if (!nw) join(it->second, i); }
    const int e = diagonal ? 1 : 0;
    for (size_t a = 0, b = 0; a < p && b < c;) { if (prev[a].from <= cur[b].to + e && cur[b].from <= prev[a].to + e) join(a, p + b); if (prev[a].to < cur[b].to) a++; else b++; }
    map<uint32_t, ll> label; map<ll, ll> size2; map<ll, char> out2;
    for (size_t i = 0; i < c; i++) { const uint32_t r = find(p + i); auto [it, nw] = label.try_emplace(r, next); if (nw) next++; cur[i].comp = it->second; size2[it->second] += cur[i].to - cur[i].from + 1; if (out[i]) out2[it->second] = 1; }
    for (auto &[k, i] : first) { const uint32_t r = find(i); auto it = label.find(r); if (it == label.end()) { bool o = outside.count(k); ended[r].first += size[k]; ended[r].second |= o; } else { size2[it->second] += size[k]; if (outside.count(k)) out2[it->second] = 1; } }
    for (auto &[r, z] : ended) if (!z.second) done.push_back(z.first); else outside_done = true;
    ended.clear(); size.swap(size2); outside.swap(out2); prev = cur;
  }
  map<uint32_t, pair<ll, bool>> ended;
  void join(uint32_t a, uint32_t b) { a = find(a); b = find(b); if (a != b) par[max(a, b)] = min(a, b); }
};
int main(int argc, char **argv) {
  const map<int, size_t> FREE{{5, 12}, {6, 35}, {7, 108}, {8, 369}, {9, 1285}, {10, 4655}, {11, 17073}, {12, 63600}, {13, 238591}, {14, 901971}, {15, 3426576}, {16, 13079255}, {17, 50107909}, {18, 192622052}, {19, 742624232}};
  if (argc < 3 || !FREE.count(atoi(argv[1]))) return 2;
  const size_t n = atoi(argv[1]), pieces = FREE.at((int)n); const int passes = argc > 3 ? atoi(argv[3]) : 1, bands = argc > 4 ? atoi(argv[4]) : 1;
  int fd = open(argv[2], O_RDONLY); struct stat st; if (fd < 0 || fstat(fd, &st)) invalid("cannot open the file", 0);
  if ((size_t)st.st_size != pieces * n * 8) invalid("wrong file size", st.st_size);
  const int32_t *C = (const int32_t *)mmap(nullptr, st.st_size, PROT_READ, MAP_SHARED, fd, 0); if (C == MAP_FAILED) invalid("mmap", 0);
  typedef array<uint64_t, 4> Key;                           // sorted cells, 5+5 bits each: 25 cells at most
  int x0 = INT_MAX, x1 = INT_MIN, y0 = INT_MAX, y1 = INT_MIN;
  for (int pass = 0; pass < passes; pass++) {
    vector<Key> shapes; shapes.reserve(pieces / passes * 1.02 + 1000);
    for (size_t i = 0; i < pieces; i++) {
      const int32_t *c = C + 2 * n * i;
      if (pass == 0) {
        uint32_t seen = 1; int stack[32], top = 1; stack[0] = 0;
        while (top) { int a = stack[--top]; for (size_t k = 0; k < n; k++) if (!(seen >> k & 1) && llabs((ll)c[2 * k] - c[2 * a]) + llabs((ll)c[2 * k + 1] - c[2 * a + 1]) == 1) { seen |= 1u << k; stack[top++] = k; } }
        if (seen != (1u << n) - 1) invalid("piece not connected", i);
        for (size_t k = 0; k < n; k++) { for (size_t l = 0; l < k; l++) if (c[2 * k] == c[2 * l] && c[2 * k + 1] == c[2 * l + 1]) invalid("cell twice", i); if (abs(c[2 * k]) > 1000000000 || abs(c[2 * k + 1]) > 1000000000) invalid("range", i);
          x0 = min(x0, c[2 * k]); x1 = max(x1, c[2 * k]); y0 = min(y0, c[2 * k + 1]); y1 = max(y1, c[2 * k + 1]); }
      }
      Key best; best.fill(~0ull);
      for (int s = 0; s < 8; s++) {
        int u[25], v[25], mu = INT_MAX, mv = INT_MAX; for (size_t k = 0; k < n; k++) { int x = s & 1 ? -c[2 * k] : c[2 * k], y = s & 2 ? -c[2 * k + 1] : c[2 * k + 1]; if (s & 4) swap(x, y); u[k] = x; v[k] = y; mu = min(mu, x); mv = min(mv, y); }
        uint16_t z[25]; for (size_t k = 0; k < n; k++) z[k] = (uint16_t)((u[k] - mu) << 5 | (v[k] - mv)); sort(z, z + n);
        Key q{}; for (size_t k = 0; k < n; k++) q[k / 6] |= (uint64_t)z[k] << (50 - 10 * (k % 6)); best = min(best, q); // 6 cells per word: n <= 24
      }
      uint64_t h = 0; for (auto z : best) h = (h ^ z) * 0x9E3779B97F4A7C15ull, h ^= h >> 32;
      if ((int)(h % passes) == pass) shapes.push_back(best);
    }
    sort(shapes.begin(), shapes.end()); if (adjacent_find(shapes.begin(), shapes.end()) != shapes.end()) invalid("two congruent pieces", 0);
    fprintf(stderr, "shapes pass %d/%d\n", pass + 1, passes);
  }
  // rows
  const ll width = (ll)x1 - x0 + 1, height = (ll)y1 - y0 + 1; Sweep fence{}, freec{}; fence.diagonal = false; freec.diagonal = true;
  vector<ll> hist(height + 1, 0); const size_t cells = pieces * n; for (size_t i = 0; i < cells; i++) hist[C[2 * i + 1] - y0]++;
  { vector<Run> r{{-1, width, 0}}; freec.row(r, {1}); }
  ll row = 0; vector<Run> cur, fr; vector<char> out; const ll per = cells / bands + 1;
  while (row < height) {
    ll end = row, cnt = 0; while (end < height && (cnt == 0 || cnt + hist[end] <= per)) cnt += hist[end++];
    vector<uint64_t> v; v.reserve(cnt); for (size_t i = 0; i < cells; i++) { const ll y = (ll)C[2 * i + 1] - y0; if (y >= row && y < end) v.push_back((uint64_t)(y - row) << 32 | (uint32_t)(C[2 * i] - x0)); }
    sort(v.begin(), v.end()); if (adjacent_find(v.begin(), v.end()) != v.end()) invalid("overlapping cells", 0);
    size_t i = 0;
    for (; row < end; row++) {
      const uint64_t r0 = row - (end - (ll)0) + 0; (void)r0;
      cur.clear(); fr.clear(); out.clear(); ll nx = -1; const uint64_t tag = i < v.size() ? v[i] >> 32 : 0;
      if (hist[row] == 0) invalid("fence not connected (empty row)", row);
      for (ll m = 0; m < hist[row]; m++, i++) { if (v[i] >> 32 != tag) invalid("internal", row); const ll x = (uint32_t)v[i]; if (!cur.empty() && cur.back().to == x - 1) cur.back().to = x; else cur.push_back({x, x, 0}); }
      for (auto &c : cur) { if (c.from > nx) fr.push_back({nx, c.from - 1, 0}); nx = c.to + 1; }
      fr.push_back({nx, width, 0});
      for (auto &f : fr) out.push_back(f.from == -1 || f.to == width);
      fence.row(cur, vector<char>(cur.size(), 0)); freec.row(fr, out);
      if (!fence.done.empty()) invalid("fence not connected", row);
    }
    fprintf(stderr, "rows up to %lld of %lld\n", end, height);
  }
  if (fence.size.size() != 1) invalid("fence not connected", fence.size.size());
  { vector<Run> r{{-1, width, 0}}; freec.row(r, {1}); if (freec.size.size() != 1) invalid("internal", 1); }
  auto &d = freec.done; sort(d.rbegin(), d.rend());
  printf("VALID n=%zu area=%lld regions=%zu second=%lld box=%lldx%lld\n", n, d.empty() ? 0 : d[0], d.size(), d.size() > 1 ? d[1] : 0, width, height);
}
