// Lemma "path sums": upper bounds for N_n(X,Y), all n <= NMAX in one run.
//   usage: pathsums NMAX < coefficients       (lines: m  b1  b2  b3  bm)
//   output: n X Y value                       (X >= Y >= 0; the value is a hexadecimal double)
// Only additions and multiplications of nonnegative numbers occur and every operation is rounded UPWARD, so the output is a rigorous upper bound.
// U[k][s][x][y] = sum of the weights of all paths whose cells before the last one use k cells altogether; s = (p,q,r) are the last three
// steps (4 = no step), r is the step into the last cell.   Compile without -ffast-math.
#include <cfenv>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef vector<double> Poly;
static int N;
static Poly mul(const Poly& a, const Poly& b) {
  Poly r(N + 1, 0.);
  for (int i = 0; i <= N; i++) if (a[i] != 0) for (int j = 0; i + j <= N; j++) r[i + j] += a[i] * b[j];
  return r;
}
int main(int c, char** v) {
  if (c < 2 || fesetround(FE_UPWARD)) return 2;
  N = atoi(v[1]);
  Poly b1(N + 1, 0.), b2 = b1, bm = b1;                       // beta = 1 + b
  b1[0] = b2[0] = bm[0] = 1;
  char s1[99], s2[99], s3[99], s4[99]; int m, seen = 0;
  while (scanf("%d %98s %98s %98s %98s", &m, s1, s2, s3, s4) == 5) { seen++; if (m <= N) { b1[m] = strtod(s1, 0); b2[m] = strtod(s2, 0); bm[m] = strtod(s4, 0); } }
  if (seen < N) { fprintf(stderr, "coefficients missing\n"); return 3; }
  Poly e3 = mul(mul(b1, b1), b1), e4 = mul(e3, b1), sq = mul(b2, b2), one(N + 1, 0.); one[0] = 1;
  const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};      // index order N < E < S < W
  const int W = 2 * N + 1;
  vector<vector<vector<double>>> U(N + 1, vector<vector<double>>(125));
  auto at = [&](int k, int s) -> vector<double>& { auto& z = U[k][s]; if (z.empty()) z.assign(W * W, 0.); return z; };
  vector<vector<double>> res(N + 1, vector<double>(W * W, 0.));
  for (int d = 0; d < 4; d++) for (int k = 1; k <= N; k++) at(k, 4 * 25 + 4 * 5 + d)[(N + DX[d]) * W + N + DY[d]] += e3[k - 1];
  for (int k = 1; k < N; k++) {
    for (int s = 0; s < 125; s++) {
      auto& q = U[k][s]; if (q.empty()) continue;
      int p1 = s / 25, p2 = s / 5 % 5, p3 = s % 5;
      for (int n = k + 1; n <= N; n++) { double f = e3[n - k - 1]; auto& t = res[n]; for (int i = 0; i < W * W; i++) t[i] += q[i] * f; }   // path ends here
      for (int d = 0; d < 4; d++) {
        if ((d + 2) % 4 == p3) continue;                                   // reversal
        if (p2 < 4 && (d + 2) % 4 == p2) continue;                         // steps x, y, -x
        const Poly* f = &sq;                                               // straight, or second corner of -y, x, x, y
        if (d != p3) { bool second = p1 < 4 && p2 == p3 && (p1 + 2) % 4 == d; if (!second) f = p3 > d ? &one : &bm; }
        for (int j = 0; k + 1 + j < N; j++) {
          double w = (*f)[j]; if (w == 0) continue;
          auto& t = at(k + 1 + j, p2 * 25 + p3 * 5 + d); int sh = DX[d] * W + DY[d];
          for (int x = N - k; x <= N + k; x++) for (int y = N - k; y <= N + k; y++) { double z = q[x * W + y]; if (z != 0) t[x * W + y + sh] += z * w; }
        }
      }
    }
    for (auto& z : U[k]) vector<double>().swap(z);
  }
  for (int n = 1; n <= N; n++) {
    res[n][N * W + N] = e4[n - 1];
    for (int x = 0; x < N; x++) for (int y = 0; y <= x; y++) {             // the mirror image gives a second valid bound
      double a = res[n][(N + x) * W + N + y], b = res[n][(N + y) * W + N + x], r = a < b ? a : b;
      if (r > 0) printf("%d %d %d %a\n", n, x, y, r);
    }
  }
}
