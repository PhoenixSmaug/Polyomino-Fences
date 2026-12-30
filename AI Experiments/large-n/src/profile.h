// Placement profile of a piece used with a given option (conditions and proof: paper, Appendix A).
// Frame of a run: the walk goes in +x direction, the region lies above. The piece lies between the vertical attachment lines x = xin and x = xout;
// in-row yin / out-row yout are the rows of the cells at the attachment edges. Falling vectors (yout < yin) are mirrored (x -> -x, in <-> out).
//   sl  number of columns by which the piece protrudes beyond x = xin (allowed only in rows > yin, and in row yin+1 only in the column next to
//       the line, and then the cell beside it on the other side of the line belongs to the piece too)
//   sr  the same at x = xout (allowed only in rows < yout)
//   f   number of columns just before x = xout without a cell above row yout, minus 1 (at most 9; needs f >= 0)
//   g   number of columns just after x = xin without a cell below row yin, minus 1 (at most 9; needs g >= 0)
#pragma once
#include "piece.h"
struct Profile { int8_t sl = 99, sr = 0, f = 0, g = 0; bool ok() const { return sl != 99; } int code() const { return ok() ? sl * 1000 + sr * 100 + f * 10 + g : 9999; } };
struct Cells { int n; int x[MAXN], y[MAXN]; };       // doubled cell centres, relative to the first midpoint, frame of the run; mirrored = 1: falling vector
struct Placement { Profile p; bool mirrored = false; int vx = 0, vy = 0; Cells c; };

inline bool better(const Profile &p, const Profile &q) {
  if (!q.ok()) return p.ok();
  if (!p.ok()) return false;
  auto k = [](const Profile &z) { return std::make_tuple(z.sl + z.sr, -std::min(z.f, z.g), -(z.f + z.g), z.sl, z.f); };
  return k(p) < k(q);
}
// all placements of the option o; the best one is returned. For D = 1 (corner): cells right of the in-line and below the out-line,
// no cell below the in-cell in the first column, none to the right of the out-cell in the last row.
static const bool stress = getenv("STRESS") != nullptr;                      // for tests: the worst valid profile instead of the best
inline Placement place(const uint32_t *row, int w, int h, const Outline &L, const Option &o, int n, const std::vector<Evaluator::Cand> &cand, int *seen = nullptr, std::vector<Placement> *every = nullptr) {
  Placement best;
  int cx[MAXN], cy[MAXN], k = 0;
  for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) if (row[y + 1] >> (x + 1) & 1) { cx[k] = 2 * x + 1; cy[k++] = 2 * y + 1; }
  REQUIRE(k == n);
  for (auto &z : cand) {
    if (!(z.o == o)) continue;
    const int i = z.i, j = z.j;
    const int r = (1 - L.dir[i]) & 3;                                     // rotate such that the in-edge points north
    auto rot = [&](int x, int y, int &p, int &q) { x -= L.mx[i]; y -= L.my[i]; for (int t = 0; t < r; t++) { int z = x; x = -y; y = z; } p = x; q = y; };
    Placement P; rot(L.mx[j], L.my[j], P.vx, P.vy); P.c.n = n;
    for (int t = 0; t < n; t++) rot(cx[t], cy[t], P.c.x[t], P.c.y[t]);
    if (o.D == 1) {
      if (!(P.vx > 0 && P.vy > 0) || L.dir[j] != ((L.dir[i] + 3) & 3)) { if (seen) *seen |= 4; continue; }
      bool good = true;                                                    // in-edge at x = 0, row 0; out-edge at y = vy, column vx
      for (int t = 0; t < n; t++) good &= P.c.x[t] > 0 && P.c.y[t] < P.vy && !(P.c.x[t] == 1 && P.c.y[t] < 0) && !(P.c.y[t] == P.vy - 1 && P.c.x[t] > P.vx);
      if (!good) continue;
      P.p = {0, 0, 0, 0}; if (every) every->push_back(P); return P;
    }
    if (o.D != 0 || P.vx != o.a || L.dir[j] != ((L.dir[i] + 2) & 3)) { if (seen) *seen |= 4; continue; }
    // profile in the rising frame
    int X[MAXN], Y[MAXN]; const bool m = P.vy < 0; P.mirrored = m;
    for (int t = 0; t < n; t++) { X[t] = m ? P.vx - P.c.x[t] : P.c.x[t]; Y[t] = m ? P.c.y[t] - P.vy : P.c.y[t]; }
    const int W = P.vx / 2, up = m ? -P.vy : P.vy;                          // columns 0..W-1 between the lines; in-row centre 0, out-row centre up
    int lo[3 * MAXN], hi[3 * MAXN]; const int S = MAXN;                     // per column: least and greatest row centre
    for (int t = 0; t < 3 * MAXN; t++) lo[t] = 9999, hi[t] = -9999;
    int sl = 0, sr = 0; bool ok = true; uint32_t rowl = 0, rowr = 0;
    for (int t = 0; t < n; t++) {
      const int c = (X[t] - 1) >> 1;
      lo[c + S] = std::min(lo[c + S], Y[t]); hi[c + S] = std::max(hi[c + S], Y[t]);
      if (c < 0) { sl = std::max(sl, -c); if (Y[t] <= 0) ok = false; if (Y[t] == 2) rowl |= 1u << (-c - 1); }
      if (c >= W) { sr = std::max(sr, c - W + 1); if (Y[t] >= up) ok = false; if (Y[t] == up - 2) rowr |= 1u << (c - W); }
    }
    // paper, Appendix A, condition (b): next to the attachment rows only the cell next to the line, and only together with its neighbour inside the strip
    auto has = [&](int x, int y) { for (int t = 0; t < n; t++) if (X[t] == x && Y[t] == y) return true; return false; };
    if (rowl > 1 || (rowl && !has(1, 2))) ok = false;
    if (rowr > 1 || (rowr && !has(2 * W - 1, up - 2))) ok = false;
    int f = -1, g = -1;
    for (int c = W - 1; c >= 0 && hi[c + S] <= up; c--) f++;
    for (int c = 0; c < W && lo[c + S] >= 0; c++) g++;
    // region side at the in-line of a flat or mirrored neighbour: in a rising run the out-side is clean (f >= 0); g >= 0 is the mirror image under rotation by 180 degrees
    if (!ok || f < 0 || sl > 8 || sr > 8) { if (seen) *seen |= ok ? 1 : 2; continue; }
    if (g < 0) g = -1;
    P.p = {(int8_t)sl, (int8_t)sr, (int8_t)std::min(f, 9), (int8_t)std::min(g, 9)};
    if (P.p.g < 0) { if (seen) *seen |= 1; continue; }
    if (up == 0) {                                                          // flat vector: must be usable next to both kinds of runs
      bool clean = sl == 0 && sr == 0;
      for (int t = 0; t < n; t++) if ((X[t] == 1 || X[t] == 2 * W - 1) && Y[t] != 0) clean = false;   // one cell in the first and in the last column
      if (!clean) continue;
    }
    if (every) every->push_back(P);                                         // for tests: all valid placements
    if (stress ? !best.p.ok() || better(best.p, P.p) : better(P.p, best.p)) best = P;
  }
  return best;
}
