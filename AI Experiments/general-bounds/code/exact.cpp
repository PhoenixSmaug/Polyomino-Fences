// All free n-ominoes: histogram of the vertices ("front") of the symmetric convex hull of the reference vectors, for psi.py, and the mean of the
// longest vector.  Every fixed polyomino is enumerated (Redelmeier's algorithm) and weighted with its number of symmetries; the weights of the
// fixed forms of one free piece add up to 8.     Usage: exact n outfile    (n <= 24; about 1 s for n = 12, a factor 4 per step)
// Output lines: number of pieces, then the front as doubled classes a c a c ...
#include "fronts.h"
#include <cstdint>
static int N; static int cx[32], cy[32], ux[400], uy[400], un = 0; static uint64_t seen[70];
static std::map<std::vector<V2>, long> M; static long total = 0; static double sum = 0;
static void record() {
  int x0 = 99, y0 = 99, x1 = 0, y1 = 0; for (int i = 0; i < N; i++) x0 = std::min(x0, cx[i]), x1 = std::max(x1, cx[i]), y0 = std::min(y0, cy[i]), y1 = std::max(y1, cy[i]);
  const int w = x1 - x0, h = y1 - y0; uint32_t r[32] = {}; for (int i = 0; i < N; i++) r[cy[i] - y0] |= 1u << (cx[i] - x0);
  int sym = 0;
  for (int g = 0; g < 8; g++) {
    if ((g & 4) && w != h) continue;
    bool same = true;
    for (int i = 0; i < N && same; i++) { int x = cx[i] - x0, y = cy[i] - y0; if (g & 4) std::swap(x, y); if (g & 1) x = w - x; if (g & 2) y = h - y; same = r[y] >> x & 1; }
    sym += same;
  }
  static std::vector<V2> P, H, Q; Q.clear(); for (int i = 0; i < N; i++) Q.push_back({cx[i], cy[i]});
  hull(Q, H); P.clear();                                     // midpoints of the edges of extreme cells contain all extreme midpoints
  for (auto z : H) { int x = 2 * z.first, y = 2 * z.second; P.push_back({x + 1, y}); P.push_back({x - 1, y}); P.push_back({x, y + 1}); P.push_back({x, y - 1}); }
  static Front F; F.run(P); M[F.F] += sym; total += sym; sum += sym * std::sqrt((double)F.l2) / 2;
}
static void rec(int from, int k) {
  const int end = un;
  for (int i = from; i < end; i++) {
    const int x = ux[i], y = uy[i]; cx[k] = x; cy[k] = y;
    if (k + 1 == N) { record(); continue; }
    const int s = un, dx[4] = {1, -1, 0, 0}, dy[4] = {0, 0, 1, -1};
    for (int h = 0; h < 4; h++) { const int p = x + dx[h], q = y + dy[h]; if (q < 0 || (q == 0 && p < 32) || (seen[q] >> p & 1)) continue; seen[q] |= 1ull << p; ux[un] = p; uy[un++] = q; }
    rec(i + 1, k + 1);
    while (un > s) { un--; seen[uy[un]] &= ~(1ull << ux[un]); }
  }
}
int main(int c, char **v) {
  if (c < 3 || (N = atoi(v[1])) < 1 || N > 24) return 2;
  seen[0] = 1ull << 32; ux[0] = 32; uy[0] = 0; un = 1; rec(0, 0);
  FILE *g = fopen(v[2], "w"); if (!g) return 2;
  for (auto &z : M) { if (z.second % 8) return 3; fprintf(g, "%ld", z.second / 8); for (auto p : z.first) fprintf(g, " %d %d", p.first, p.second); fprintf(g, "\n"); }
  fclose(g); printf("n = %d: %ld free pieces, %zu fronts, mean longest vector %.6f\n", N, total / 8, M.size(), sum / total);
}
