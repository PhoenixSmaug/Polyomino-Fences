// Convex hulls in integers, and the "front" of a set of points: the vertices (class a >= c >= 0, same scale as the input) in the sector 0..45 degrees
// of the convex hull of all eight images of all differences.  Used by exact.cpp and mc.cpp.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <utility>
#include <vector>
typedef std::pair<int, int> V2;
inline long crs(V2 o, V2 a, V2 b) { return (long)(a.first - o.first) * (b.second - o.second) - (long)(a.second - o.second) * (b.first - o.first); }
inline void hull(std::vector<V2> &Q, std::vector<V2> &H) {
  std::sort(Q.begin(), Q.end()); Q.erase(std::unique(Q.begin(), Q.end()), Q.end());
  const int m = Q.size(); if (m < 3) { H = Q; return; }
  H.assign(2 * m + 2, {0, 0}); int k = 0;
  for (int i = 0; i < m; i++) { while (k >= 2 && crs(H[k - 2], H[k - 1], Q[i]) <= 0) k--; H[k++] = Q[i]; }
  const int lo = k + 1;
  for (int i = m - 2; i >= 0; i--) { while (k >= lo && crs(H[k - 2], H[k - 1], Q[i]) <= 0) k--; H[k++] = Q[i]; }
  H.resize(k - 1);
}
struct Front {
  std::vector<V2> H, F; long l2; double tlo, thi;          // hull; front; squared length, smallest and largest sorted angle of the longest differences
  std::vector<int> best;
  void run(std::vector<V2> &pts) {
    hull(pts, H); l2 = 0; tlo = 9; thi = -1; int m = 0;
    for (size_t i = 0; i < H.size(); i++) for (size_t j = 0; j < i; j++) {
      int a = std::abs(H[i].first - H[j].first), c = std::abs(H[i].second - H[j].second); if (a < c) std::swap(a, c);
      const long L = (long)a * a + (long)c * c;
      if (L >= l2) { const double t = std::atan2(c, a); if (L > l2) l2 = L, tlo = thi = t; else tlo = std::min(tlo, t), thi = std::max(thi, t); }
      if ((int)best.size() <= a) best.resize(a + 1, -1);
      best[a] = std::max(best[a], c); m = std::max(m, a);
    }
    std::vector<V2> Q, K; F.clear();
    for (int a = 0; a <= m; a++) if (best[a] >= 0) { for (int s = -1; s <= 1; s += 2) for (int t = -1; t <= 1; t += 2) { Q.push_back({s * a, t * best[a]}); Q.push_back({s * best[a], t * a}); } best[a] = -1; }
    hull(Q, K); for (auto v : K) if (v.second >= 0 && v.first >= v.second) F.push_back(v);
    std::sort(F.begin(), F.end(), [](V2 x, V2 y) { return (long)x.second * y.first < (long)y.second * x.first; });
  }
};
