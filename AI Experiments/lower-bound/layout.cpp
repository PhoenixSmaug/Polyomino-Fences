// layout n pieces.bin polygon.txt out.txt [seed]
// Places real pieces along a polygon found by the search: for every vector a random unused piece with the right option; if it overlaps one of the
// last 8 pieces, other pieces and reflections are tried, with backtracking. Output: lines "id x y", one per cell.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned char u8;
typedef pair<int, int> P2;
static const int dx[4] = {0, 1, 0, -1}, dy[4] = {1, 0, -1, 0};
int n;
struct Pl {
  vector<P2> c;
}; // cells relative to start midpoint, doubled coords (centres), frame start edge DOWN
static P2 rot(P2 p, int k) {
  k &= 3;
  while (k--) p = {-p.second, p.first};
  return p;
}
void places(const u8 *c0, int wx, int wy, int wD, int wp, vector<Pl> &res) {
  res.clear();
  for (int mir = 0; mir < 2; mir++) {
    int cx[16], cy[16];
    int bi = 0;
    for (int i = 0; i < n; i++) {
      cx[i] = c0[i] >> 4;
      cy[i] = c0[i] & 15;
      if (mir) swap(cx[i], cy[i]);
      if (cx[i] < cx[bi] || (cx[i] == cx[bi] && cy[i] < cy[bi])) bi = i;
    }
    bool g[18][18] = {};
    for (int i = 0; i < n; i++) g[cx[i] + 1][cy[i] + 1] = 1;
    int X[40], Y[40], d[80], ab[80], L = 0, x = cx[bi], y = cy[bi], D = 0, A = 0;
    int sx = x, sy = y;
    do {
      X[L] = 2 * x;
      Y[L] = 2 * y;
      d[L] = D;
      ab[L] = A;
      L++;
      x += dx[D];
      y += dy[D];
      int ex = dx[D], ey = dy[D], rx = dx[(D + 1) & 3], ry = dy[(D + 1) & 3];
      auto at = [&](int px, int py) { return g[(2 * x + px - 1) / 2 + 1][(2 * y + py - 1) / 2 + 1]; };
      if (!at(ex + rx, ey + ry)) {
        D = (D + 1) & 3;
        A--;
      } else if (at(ex - rx, ey - ry)) {
        D = (D + 3) & 3;
        A++;
      }
    } while (x != sx || y != sy || D != 0);
    X[L] = X[0];
    Y[L] = Y[0];
    for (int i = 0; i < L; i++) d[i + L] = d[i], ab[i + L] = ab[i] - 4;
    for (int i = 0; i < L; i++) {
      int mx = (X[i] + X[i + 1]) / 2, my = (Y[i] + Y[i + 1]) / 2;
      int s = 0, lx = mx, ly = my;
      for (int j = i + 1; j < i + L; j++) {
        int q = j % L;
        s += lx * Y[q] - ly * X[q];
        lx = X[q];
        ly = Y[q];
        if (ab[j] - ab[i] + 2 != wD) continue;
        int ax = (X[q] + X[q + 1]) / 2, ay = (Y[q] + Y[q + 1]) / 2;
        P2 v = rot({ax - mx, ay - my}, d[i]);
        if (v.first != wx || v.second != wy) continue;
        int t = s + lx * ay - ly * ax + ax * my - ay * mx;
        if (-t != wp) continue;
        Pl p;
        for (int k = 0; k < n; k++) p.c.push_back(rot({2 * cx[k] + 1 - mx, 2 * cy[k] + 1 - my}, d[i]));
        res.push_back(p);
      }
    }
  }
}
int main(int ac, char **av) {
  n = atoi(av[1]);
  mt19937_64 R(ac > 5 ? atoi(av[5]) : 1);
  const int W = 8;
  struct Sl {
    int x, y, k, a, c, D;
    ll m;
  };
  vector<Sl> sl;
  map<array<int, 3>, int> cid;
  vector<array<ll, 4>> X;
  vector<vector<pair<int, ll>>> need; // type -> (class/pen id, count)
  map<array<int, 4>, int> gid;
  vector<array<int, 4>> G;
  ll A8 = 0;
  {
    ifstream f(av[3]);
    string w;
    while (f >> w) {
      if (w == "A8") f >> A8;
      else if (w == "S") {
        Sl s;
        f >> s.x >> s.y >> s.k >> s.a >> s.c >> s.D >> s.m;
        sl.push_back(s);
      } else {
        int t, a, c, D, p;
        ll m;
        f >> t >> a >> c >> D >> p >> m;
        array<int, 4> z{a, c, D, p};
        if (!gid.count(z)) {
          gid[z] = G.size();
          G.push_back(z);
        }
        if ((int)need.size() <= t) need.resize(t + 1);
        need[t].push_back({gid[z], m});
      }
    }
  }
  vector<u8> pc;
  vector<uint32_t> ty;
  {
    FILE *f = fopen(av[2], "rb");
    uint32_t t;
    u8 b[16];
    while (fread(&t, 4, 1, f) == 1) {
      if (fread(b, 1, n, f) != (size_t)n) abort();
      ty.push_back(t);
      pc.insert(pc.end(), b, b + n);
    }
    fclose(f);
  }
  int N = ty.size();
  vector<int> ord(N);
  iota(ord.begin(), ord.end(), 0);
  shuffle(ord.begin(), ord.end(), R);
  // pool per class (a,c,D); piece -> pen
  map<array<int, 3>, vector<int>> pool;
  vector<int> pen(N);
  for (int i : ord) {
    auto &v = need.at(ty[i]);
    while (!v.empty() && !v.back().second) v.pop_back();
    if (v.empty()) {
      puts("type count mismatch");
      return 1;
    }
    v.back().second--;
    auto &z = G[v.back().first];
    pen[i] = z[3];
    pool[{z[0], z[1], z[2]}].push_back(i);
  }
  vector<int> seq;
  for (size_t i = 0; i < sl.size();) { // corners of one run: alternate + and -
    if (sl[i].D == 0) {
      for (ll k = 0; k < sl[i].m; k++) seq.push_back(i);
      i++;
      continue;
    }
    vector<int> a, b;
    size_t j = i;
    while (j < sl.size() && sl[j].D) {
      for (ll k = 0; k < sl[j].m; k++) (sl[j].D > 0 ? a : b).push_back(j);
      j++;
    }
    for (size_t k = 0; k < a.size(); k++) {
      seq.push_back(a[k]);
      if (k < b.size()) seq.push_back(b[k]);
    }
    i = j;
  }
  int T = seq.size();
  if (T != N) {
    printf("sequence %d pieces %d\n", T, N);
    return 1;
  }
  vector<vector<P2>> cells(T);
  vector<int> who(T);
  vector<P2> pos(T + 1);
  pos[0] = {0, 0};
  int t = 0;
  ll back = 0, stuck = 0;
  int far = 0;
  vector<Pl> L;
  while (t < T) {
    auto &s = sl[seq[t]];
    auto &pl = pool[{s.a, s.c, s.D}];
    P2 v = rot({s.x, s.y}, -s.k & 3);
    bool ok = 0;
    int tries = min<int>(80, 2 * pl.size());
    for (int q = 0; q < tries && !ok; q++) {
      int e = R() % pl.size();
      int i = pl[e];
      places(&pc[(size_t)i * n], v.first, v.second, s.D, pen[i], L);
      shuffle(L.begin(), L.end(), R);
      for (auto &p : L) {
        auto &c = cells[t];
        c.clear();
        for (auto &z : p.c) {
          P2 r = rot(z, s.k);
          c.push_back({r.first + pos[t].first, r.second + pos[t].second});
        }
        bool good = 1;
        auto chk = [&](int u) {
          for (auto &a : cells[u])
            for (auto &b : c)
              if (a == b) return false;
          return true;
        };
        for (int u = t - 1; u >= 0 && u >= t - W && good; u--) good = chk(u);
        if (good && t >= T - W)
          for (int u = 0; u < W && u < t - W && good; u++) good = chk(u);
        if (good) {
          ok = 1;
          who[t] = i;
          pl[e] = pl.back();
          pl.pop_back();
          pos[t + 1] = {pos[t].first + s.x, pos[t].second + s.y};
          t++;
          break;
        }
      }
    }
    if (ok) {
      if (t > far) far = t, stuck = 0;
      continue;
    }
    back++;
    stuck++;
    if (back % 1000000 == 0) fprintf(stderr, "back %lld t %d far %d\n", back, t, far);
    int z = 1 + R() % 6;
    if (stuck > 2000) z = 1 + R() % min<ll>(T / 4 + 1, stuck / 20);
    if (stuck > 200000) {
      printf("stuck at %d of %d\n", t, T);
      return 1;
    }
    while (z-- && t > 0) {
      t--;
      auto &o = sl[seq[t]];
      pool[{o.a, o.c, o.D}].push_back(who[t]);
    }
  }
  if (pos[T] != P2{0, 0}) {
    puts("not closed");
    return 1;
  }
  FILE *f = fopen(av[4], "w");
  static char buf[1 << 20];
  setvbuf(f, buf, _IOFBF, 1 << 20);
  for (int i = 0; i < T; i++)
    for (auto &c : cells[i]) fprintf(f, "%d %d %d\n", who[i] + 1, (c.first - 1) >> 1, (c.second - 1) >> 1);
  fclose(f);
  printf("written, target area %lld+%lld/8, backtracks %lld\n", A8 / 8, A8 % 8, back);
}
