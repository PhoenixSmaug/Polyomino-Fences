// verify n fence.txt
// Checks a fence cell by cell against the definition and computes its area. fence.txt: one line "piece x y" per cell, piece > 0.
//   1 every piece has n cells and is 4-connected;  2 the pieces are pairwise incongruent and their number is the number of free n-ominoes,
//   so each free n-omino occurs exactly once;  3 no two pieces overlap;  4 the fence is 4-connected;
//   5 area = number of cells of the largest 8-connected component of free cells that is not the outside.
// The grid is never stored: free cells are treated as horizontal runs, so the memory is proportional to the number of fence cells.
// Prints "VALID ... area=..." and returns 0, or "INVALID: reason" and returns 1.
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
typedef long long ll;

[[noreturn]] void invalid(const char *reason, ll detail) { printf("INVALID: %s (%lld)\n", reason, detail); exit(1); }

struct UnionFind {
  vector<uint32_t> parent;
  explicit UnionFind(size_t n) : parent(n) { iota(parent.begin(), parent.end(), 0u); }
  uint32_t find(uint32_t a) { while (parent[a] != a) a = parent[a] = parent[parent[a]]; return a; }
  void join(uint32_t a, uint32_t b) { a = find(a); b = find(b); if (a != b) parent[max(a, b)] = min(a, b); }
};
struct Cell { uint32_t piece; int x, y; };
struct Run { ll from, to; };                                   // free cells from <= x <= to in one row

int main(int argc, char **argv) {
  const map<int, size_t> FREE{{5, 12}, {6, 35}, {7, 108}, {8, 369}, {9, 1285}, {10, 4655}, {11, 17073}, {12, 63600},
                              {13, 238591}, {14, 901971}, {15, 3426576}};                                // OEIS A000105
  if (argc != 3 || !FREE.count(atoi(argv[1]))) { fprintf(stderr, "usage: verify n fence.txt   (5 <= n <= 15)\n"); return 2; }
  const size_t n = atoi(argv[1]), pieces = FREE.at((int)n);

  vector<Cell> cells;
  cells.reserve(n * pieces);
  { FILE *f = fopen(argv[2], "r");
    if (!f) invalid("cannot open the file", 0);
    ll p, x, y; int r;
    while ((r = fscanf(f, "%lld %lld %lld", &p, &x, &y)) == 3) {
      if (p <= 0 || p > UINT32_MAX || llabs(x) > 1000000000 || llabs(y) > 1000000000) invalid("number out of range", p);
      if (cells.size() == n * pieces) invalid("too many cells", (ll)cells.size() + 1);
      cells.push_back({(uint32_t)p, (int)x, (int)y});
    }
    if (r != EOF) invalid("line is not of the form 'piece x y'", (ll)cells.size() + 1);
    fclose(f); }
  if (cells.size() != n * pieces) invalid("wrong number of cells", (ll)cells.size());

  // 1, 2: the pieces
  sort(cells.begin(), cells.end(), [](const Cell &a, const Cell &b) { return a.piece < b.piece; });
  vector<unsigned __int128> shapes;                            // canonical form: sorted cells, 4+4 bits each
  for (size_t i = 0; i < cells.size(); i += n) {
    const Cell *c = &cells[i];
    for (size_t k = 1; k < n; k++) if (c[k].piece != c[0].piece) invalid("piece with fewer than n cells", c[0].piece);
    if (i + n < cells.size() && c[n].piece == c[0].piece) invalid("piece with more than n cells", c[0].piece);
    vector<size_t> reached{0};
    vector<bool> seen(n, false);
    seen[0] = true;
    for (size_t h = 0; h < reached.size(); h++) for (size_t k = 0; k < n; k++)
      if (!seen[k] && llabs((ll)c[k].x - c[reached[h]].x) + llabs((ll)c[k].y - c[reached[h]].y) == 1) { seen[k] = true; reached.push_back(k); }
    if (reached.size() != n) invalid("piece not connected", c[0].piece);      // connected, so it fits into a 15 x 15 box
    unsigned __int128 best = ~(unsigned __int128)0;
    for (int symmetry = 0; symmetry < 8; symmetry++) {
      vector<pair<int, int>> t;
      int x0 = INT_MAX, y0 = INT_MAX;
      for (size_t k = 0; k < n; k++) {
        int x = symmetry & 1 ? -c[k].x : c[k].x, y = symmetry & 2 ? -c[k].y : c[k].y;
        if (symmetry & 4) swap(x, y);
        t.push_back({x, y}); x0 = min(x0, x); y0 = min(y0, y);
      }
      sort(t.begin(), t.end());
      unsigned __int128 key = 0;
      for (auto [x, y] : t) key = key << 8 | (unsigned)((x - x0) << 4 | (y - y0));
      best = min(best, key);
    }
    shapes.push_back(best);
  }
  if (shapes.size() != pieces) invalid("wrong number of pieces", (ll)shapes.size());
  sort(shapes.begin(), shapes.end());
  if (adjacent_find(shapes.begin(), shapes.end()) != shapes.end()) invalid("two congruent pieces", 0);
  vector<unsigned __int128>().swap(shapes);

  // 3: overlaps. From here on: cells as (row, column), sorted
  int x0 = INT_MAX, x1 = INT_MIN, y0 = INT_MAX, y1 = INT_MIN;
  for (auto &c : cells) { x0 = min(x0, c.x); x1 = max(x1, c.x); y0 = min(y0, c.y); y1 = max(y1, c.y); }
  const ll width = (ll)x1 - x0 + 1, height = (ll)y1 - y0 + 1;
  const uint64_t ROW = 1ull << 32;
  vector<uint64_t> fence;                                      // row * 2^32 + column
  fence.reserve(cells.size());
  for (auto &c : cells) fence.push_back((uint64_t)((ll)c.y - y0) * ROW + (uint64_t)((ll)c.x - x0));
  vector<Cell>().swap(cells);
  sort(fence.begin(), fence.end());
  if (adjacent_find(fence.begin(), fence.end()) != fence.end()) invalid("overlapping cells", 0);

  // 4: connectivity of the fence
  { UnionFind u(fence.size());
    size_t below = 0;
    for (size_t i = 0; i < fence.size(); i++) {
      if (i && fence[i] == fence[i - 1] + 1) u.join(i, i - 1);                 // left neighbour (columns are < 2^32 - 1, so no wrap-around)
      if (fence[i] < ROW) continue;
      while (fence[below] < fence[i] - ROW) below++;
      if (fence[below] == fence[i] - ROW) u.join(i, below);
    }
    for (size_t i = 0; i < fence.size(); i++) if (u.find(i) != 0) invalid("fence not connected", 0); }

  // 5: runs of free cells, in the box enlarged by one cell on every side; run 0 is the row below the fence and belongs to the outside
  vector<Run> run{{-1, width}};
  vector<size_t> first{0};                                     // first[r] = index of the first run of row r-1
  size_t i = 0;
  for (ll row = 0; row <= height; row++) {
    first.push_back(run.size());
    ll next = -1;
    for (; i < fence.size() && (ll)(fence[i] / ROW) == row; i++) {
      const ll x = (ll)(fence[i] % ROW);
      if (x > next) run.push_back({next, x - 1});
      next = x + 1;
    }
    run.push_back({next, width});
  }
  first.push_back(run.size());
  UnionFind u(run.size());
  for (size_t r = 1; r + 1 < first.size(); r++) {              // runs in consecutive rows touch, also diagonally
    size_t a = first[r - 1], b = first[r];
    while (a < first[r] && b < first[r + 1]) {
      if (run[a].from <= run[b].to + 1 && run[b].from <= run[a].to + 1) u.join(a, b);
      if (run[a].to < run[b].to) a++; else b++;
    }
  }
  vector<ll> size(run.size(), 0);
  for (size_t r = 0; r < run.size(); r++) size[u.find(r)] += run[r].to - run[r].from + 1;
  vector<ll> region;
  for (size_t r = 1; r < size.size(); r++) if (size[r]) region.push_back(size[r]);        // component 0 is the outside
  sort(region.rbegin(), region.rend());
  printf("VALID n=%zu area=%lld regions=%zu second=%lld box=%lldx%lld\n", n, region.empty() ? 0 : region[0], region.size(),
         region.size() > 1 ? region[1] : 0, width, height);
  return 0;
}
