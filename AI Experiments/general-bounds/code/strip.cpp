// Theorem "square-root growth": rigorous upper bound for the transfer eigenvalue Lambda_m(u), u = p/q.
//   usage: strip m p q [iterations]        strip count m L   (test: number of admissible subsets of an m x L rectangle)
// A state describes one column: row i has the value 0 (empty), 1 (occupied, its component has reached the first or the last row) or a label >= 2 of
// a component that has not. Labels are numbered in the order of first appearance; 4 bits per row, m <= 14.
// A column is processed row by row. The sum over all successors of a state is a linear map M; M x <= Lambda x for one positive vector x proves the bound.
// x is found with floating point numbers, the inequality is checked with integers:
//   Y = positive integers <= 2^38 + 1, a = q^m M Y.  Every state has at most one successor per subset of the rows, so a <= (p+q)^m max Y, and the
//   program tests that this is below 2^127. Hence no 128-bit overflow is possible.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128;
static int m;
static inline int get(u64 s, int i) { return (s >> (4 * i)) & 15; }
static inline u64 put(u64 s, int i, int v) { return (s & ~(15ULL << (4 * i))) | ((u64)v << (4 * i)); }
static u64 canon(u64 s) { int mp[16] = {0}, k = 2; mp[1] = 1; u64 r = 0; for (int i = 0; i < m; i++) { int a = get(s, i); if (a > 1 && !mp[a]) mp[a] = k++; r |= (u64)mp[a] << (4 * i); } return r; }
static u64 relabel(u64 s, int a, int b) { for (int i = 0; i < m; i++) if (get(s, i) == a) s = put(s, i, b); return s; }
// Row i of the new column is empty: forbidden if the old cell was the last one of a component that has not reached the first or last row.
static bool empty_row(u64 s, int i, u64& out) {
  int a = get(s, i); u64 t = put(s, i, 0);
  if (a > 1) { bool found = false; for (int j = 0; j < m; j++) if (get(t, j) == a) found = true; if (!found) return false; }
  out = canon(t); return true;
}
// Row i of the new column is occupied: it continues the component of the old cell (or starts one) and is joined with the cell in row i-1 of the new column.
static u64 occupied_row(u64 s, int i) {
  int a = get(s, i), l = a ? a : 15; u64 t = put(s, i, l);
  if (i > 0) { int b = get(t, i - 1); if (b && b != l) { if (b == 1) { t = relabel(t, l, 1); l = 1; } else if (l == 1) t = relabel(t, b, 1); else t = relabel(t, b, l); } }
  if ((i == 0 || i == m - 1) && l != 1) t = relabel(t, l, 1);
  return canon(t);
}
struct Layer { vector<int> e, o; size_t n; };           // successors for "empty" (-1: forbidden) and "occupied"
static vector<u64> S; static vector<Layer> L;
static void build() {                                   // all states reachable from the full column and the empty column
  u64 full = 0; for (int i = 0; i < m; i++) full = put(full, i, 1);
  S = {0, full}; sort(S.begin(), S.end());
  while (true) {
    L.assign(m, {}); vector<u64> cur = S;
    for (int i = 0; i < m; i++) {
      size_t k0 = cur.size(); vector<u64> nx, E(k0), O(k0); vector<char> ok(k0); nx.reserve(2 * k0);
      for (size_t k = 0; k < k0; k++) { ok[k] = empty_row(cur[k], i, E[k]); if (ok[k]) nx.push_back(E[k]); O[k] = occupied_row(cur[k], i); nx.push_back(O[k]); }
      sort(nx.begin(), nx.end()); nx.erase(unique(nx.begin(), nx.end()), nx.end());
      L[i].n = nx.size(); L[i].e.resize(k0); L[i].o.resize(k0);
      auto idx = [&](u64 x) { return (int)(lower_bound(nx.begin(), nx.end(), x) - nx.begin()); };
      for (size_t k = 0; k < k0; k++) { L[i].e[k] = ok[k] ? idx(E[k]) : -1; L[i].o[k] = idx(O[k]); }
      cur.swap(nx);
    }
    vector<u64> all; set_union(S.begin(), S.end(), cur.begin(), cur.end(), back_inserter(all));
    if (all.size() == S.size()) {                       // closed: let the last layer point into S
      auto pos = [&](int k) { return (int)(lower_bound(S.begin(), S.end(), cur[k]) - S.begin()); };
      for (auto& x : L[m - 1].e) if (x >= 0) x = pos(x);
      for (auto& x : L[m - 1].o) x = pos(x);
      L[m - 1].n = S.size(); return;
    }
    S.swap(all);
  }
}
template <class T> static vector<T> apply(const vector<T>& y, T we, T wo, bool transpose) {   // y -> M y (or the transposed map), weights we, wo
  vector<T> a = y;
  if (!transpose) for (int i = m - 1; i >= 0; i--) { vector<T> b(L[i].e.size()); for (size_t k = 0; k < b.size(); k++) b[k] = (L[i].e[k] >= 0 ? a[L[i].e[k]] * we : 0) + a[L[i].o[k]] * wo; a.swap(b); }
  else for (int i = 0; i < m; i++) { vector<T> b(L[i].n, 0); for (size_t k = 0; k < a.size(); k++) { if (L[i].e[k] >= 0) b[L[i].e[k]] += a[k] * we; b[L[i].o[k]] += a[k] * wo; } a.swap(b); }
  return a;
}
int main(int c, char** v) {
  if (c == 4 && !strcmp(v[1], "count")) {
    m = atoi(v[2]); build(); vector<u64> y(S.size(), 0); y[0] = 1;            // S[0] is the empty column
    for (int j = atoi(v[3]); j--;) y = apply<u64>(y, 1, 1, true);
    u64 t = 0; for (size_t k = 0; k < S.size(); k++) { bool ok = true; for (int i = 0; i < m; i++) if (get(S[k], i) > 1) ok = false; if (ok) t += y[k]; }
    printf("%llu\n", (unsigned long long)t); return 0;
  }
  if (c < 4) return 2;
  m = atoi(v[1]); int p = atoi(v[2]), q = atoi(v[3]), it = c > 4 ? atoi(v[4]) : 120; if (m < 1 || m > 14) return 2;
  build(); size_t n = S.size(); double u = (double)p / q, lam = 0; vector<double> y(n, 1.);
  for (int t = 0; t < it; t++) { auto a = apply<double>(y, 1., u, false); double mx = 0; lam = 0; for (size_t k = 0; k < n; k++) { lam = max(lam, a[k] / y[k]); mx = max(mx, a[k]); } for (size_t k = 0; k < n; k++) y[k] = a[k] / mx; }
  vector<u128> Y(n); u128 top = 0; for (size_t k = 0; k < n; k++) { Y[k] = (u128)floor(ldexp(y[k], 38)) + 1; top = max(top, Y[k]); }
  long double bits = m * log2l((long double)(p + q)) + log2l((long double)top);
  if (bits > 126.9L) { printf("overflow possible\n"); return 1; }
  auto a = apply<u128>(Y, (u128)q, (u128)p, false);
  // the smallest integer c with a_k <= (c / 10^6) q^m Y_k for all k: compare ceil(a_k / (q^m Y_k / 10^6))
  u128 D = 1; for (int i = 0; i < m; i++) D *= q;
  u64 best = 0;
  for (size_t k = 0; k < n; k++) { u128 unit = D * Y[k] / 1000000;            // rounded down, so the quotient is rounded up
    u64 r = (u64)(a[k] / unit) + 1; best = max(best, r); }
  printf("m %d u %d/%d states %zu Lambda_float %.9f bits %.1Lf Lambda_bound %llu/1000000\n", m, p, q, n, lam, bits, (unsigned long long)best);
}
