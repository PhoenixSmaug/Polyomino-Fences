// Enumeration of all fixed polyominoes with at most N cells (Redelmeier's algorithm; every row is a 64-bit word).
//   slots N       prints for k = 1..N:  k  a(k)  [z^k]b1  [z^k]b2  [z^k]b3  [z^k]bm
//   slots N x     prints X Y N_N(X,Y): the number of pairs (P, s) with s, s+(X,Y) in P, for X >= Y >= 0  (used as a test)
// b1: pairs (Q,r), r in Q, north neighbour of r not in Q;  b2: north, north-west not in Q;  b3: north, north-west, north-east not in Q;
// bm: south, south-east, east not in Q.   (Lemma "path sums")
#include <cstdint>
#include <cstdio>
#include <cstdlib>
typedef unsigned long long u;
static int N, pairs_mode;
static uint64_t row_[70], seen[70];                 // cells of the current polyomino; cells already listed as candidates (x offset 32)
static int cx[40], cy[40], ux[400], uy[400], un = 0;
static u cnt[40], b1[40], b2[40], b3[40], bm[40], H[40][40];
static void record(int k) {
  cnt[k]++;
  if (!pairs_mode)
    for (int y = 0; y < k && row_[y]; y++) {
      uint64_t r = row_[y], up = row_[y + 1], dn = y ? row_[y - 1] : 0;
      uint64_t n = r & ~up, nw = n & ~(up << 1), all = nw & ~(up >> 1);
      b1[k] += __builtin_popcountll(n); b2[k] += __builtin_popcountll(nw); b3[k] += __builtin_popcountll(all);
      bm[k] += __builtin_popcountll(r & ~dn & ~(r >> 1) & ~(dn >> 1));
    }
  else if (k == N)
    for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { int x = cx[i] - cx[j], y = cy[i] - cy[j]; if (x >= y && y >= 0) H[x][y]++; }
}
static void rec(int from, int k) {
  int end = un;
  for (int i = from; i < end; i++) {
    int x = ux[i], y = uy[i]; row_[y] |= 1ull << x; cx[k] = x; cy[k] = y; record(k + 1);
    if (k + 1 < N) {
      int s = un; const int dx[4] = {1, -1, 0, 0}, dy[4] = {0, 0, 1, -1};
      for (int h = 0; h < 4; h++) { int p = x + dx[h], q = y + dy[h];
        if (q < 0 || (q == 0 && p < 32) || (seen[q] >> p & 1)) continue;
        seen[q] |= 1ull << p; ux[un] = p; uy[un++] = q; }
      rec(i + 1, k + 1);
      while (un > s) { un--; seen[uy[un]] &= ~(1ull << ux[un]); }
    }
    row_[y] &= ~(1ull << x);
  }
}
int main(int c, char** v) {
  if (c < 2 || (N = atoi(v[1])) < 1 || N > 24) return 2;
  pairs_mode = c > 2; seen[0] = 1ull << 32; ux[0] = 32; uy[0] = 0; un = 1; rec(0, 0);
  if (!pairs_mode) for (int k = 1; k <= N; k++) printf("%d %llu %llu %llu %llu %llu\n", k, cnt[k], b1[k], b2[k], b3[k], bm[k]);
  else for (int x = 0; x < N; x++) for (int y = 0; y <= x; y++) if (H[x][y]) printf("%d %d %llu\n", x, y, H[x][y]);
}
