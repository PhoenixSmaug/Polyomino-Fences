// pieces n weights.txt S M0 M1 fold|frame out [threads]
// Generates all free n-ominoes (n <= 15), lists for every piece the options worth keeping, and groups pieces with equal lists into types.
//
// weights.txt: lines "a c G": weight of the vector class (a,c) in doubled coordinates (the gradient of 64 F, see prepare() in search.py).
// value(option) = G[a,c] - S p,  p = -8 Delta.  Options that are worse than the best one by more than M0 (D = 0) or M1 (D != 0) are dropped.
// Mode "frame" (used here): only options that fit the polygon model of anneal.cpp: D = 0, D = 1 (corner) and D = -1 (inward corner).
// Output: out.types   "N types", then per type "multiplicity k" and k lines "a c D B p loss"
//         out.pieces  binary, per piece uint32 type and n bytes (x<<4|y)
//         out.hist    statistics of the best options
#include <bits/stdc++.h>
#include <thread>
using namespace std;
typedef long long ll;
typedef unsigned char u8;
int n;
ll G[40][40], mu = 0, S, M0, M1;
bool fr;
struct Opt {
  int a, c, D, B, p;
  ll l;
};
struct Shard {
  unordered_map<string, uint32_t> id;
  vector<string> key;
  vector<ll> mult;
  vector<uint32_t> pt;
  vector<u8> cells;
  map<array<int, 4>, ll> hist;
  ll sump = 0;
};
static const int dx[4] = {0, 1, 0, -1}, dy[4] = {1, 0, -1, 0}; // clockwise with y up: N,E,S,W
void piece(const u8 *c, Shard &s) {                            // c sorted codes x<<4|y
  bool g[18][18] = {};
  for (int i = 0; i < n; i++) g[(c[i] >> 4) + 1][(c[i] & 15) + 1] = 1;
  int X[40], Y[40], d[80], ab[80], L = 0;
  int x = (c[0] >> 4), y = (c[0] & 15), D = 0, A = 0;
  int sx = x, sy = y; // left edge of smallest cell, going up, interior on the right
  auto cell = [&](int a, int b) { return g[a + 1][b + 1]; };
  do {
    X[L] = 2 * x;
    Y[L] = 2 * y;
    d[L] = D;
    ab[L] = A;
    L++;
    x += dx[D];
    y += dy[D];
    // cells ahead: AR, AL of vertex (x,y) w.r.t. direction D
    int ex = dx[D], ey = dy[D], rx = dx[(D + 1) & 3], ry = dy[(D + 1) & 3];
    auto at = [&](int px, int py) { return cell((2 * x + px - 1) / 2, (2 * y + py - 1) / 2); };
    if (!at(ex + rx, ey + ry)) {
      D = (D + 1) & 3;
      A--;
    } else if (at(ex - rx, ey - ry)) {
      D = (D + 3) & 3;
      A++;
    }
  } while (x != sx || y != sy || D != 0);
  if (A != -4) {
    fprintf(stderr, "rotation %d\n", A);
    abort();
  }
  X[L] = X[0];
  Y[L] = Y[0];
  for (int i = 0; i < L; i++) d[i + L] = d[i], ab[i + L] = ab[i] - 4;
  map<array<int, 4>, int> o;
  if (!fr) o[{0, 0, 0, 0}] = 0;
  static thread_local int best[40][40][24][2];
  static thread_local vector<array<int, 4>> used;
  static thread_local bool init = 0;
  if (!init) {
    memset(best, 127, sizeof best);
    init = 1;
  }
  used.clear();
  for (int i = 0; i < L; i++) {
    int mx = (X[i] + X[i + 1]) / 2, my = (Y[i] + Y[i + 1]) / 2;
    int s = 0, lx = mx, ly = my;
    for (int j = i + 1; j < i + L; j++) {
      int q = j % L;
      s += lx * Y[q] - ly * X[q];
      lx = X[q];
      ly = Y[q];
      int ax = (X[q] + X[q + 1]) / 2, ay = (Y[q] + Y[q + 1]) / 2;
      int t = s + lx * ay - ly * ax + ax * my - ay * mx; // 8*area (counterclockwise positive)
      int R = ab[j] - ab[i] + 2;
      int vx = ax - mx, vy = ay - my;
      int B = abs((X[q] - X[(i + 1) % L] + Y[q] - Y[(i + 1) % L]) / 2) & 1;
      if (fr) { // frame with start edge (from i+1 to i) = DOWN, i.e. path edge i = UP: rotate so that dir d[i] -> N
        int fx = vx, fy = vy;
        for (int k = 0; k < d[i]; k++) {
          int z = fx;
          fx = -fy;
          fy = z;
        }
        if (R == 0) {
          if (fx <= 0 || abs(fy) > fx) continue;
        } else if (R == 1) {
          if (fx <= 0 || fy <= 0) continue;
        } else if (R == -1) {
          if (fx <= 0 || fy >= 0) continue;
        } else continue;
      }
      int a = abs(vx), b = abs(vy);
      if (a < b) swap(a, b);
      int &w = best[a][b][R + 12][B];
      if (w > 1e9) used.push_back({a, b, R, B});
      w = min(w, -t);
    }
  }
  vector<Opt> v;
  ll bv = LLONG_MIN;
  if (!fr) used.push_back({0, 0, 0, 0}), best[0][0][12][0] = 0;
  sort(used.begin(), used.end());
  int bi = -1;
  for (auto &u : used) {
    int &w = best[u[0]][u[1]][u[2] + 12][u[3]];
    Opt z{u[0], u[1], u[2], u[3], w, G[u[0]][u[1]] - S * w - mu * u[2]};
    w = 0x7f7f7f7f;
    if ((!fr || z.D == 0) && z.l > bv) bv = z.l, bi = v.size();
    v.push_back(z);
  }
  string k;
  if (bi < 0) {
    fprintf(stderr, "piece without option\n");
    abort();
  }
  s.hist[{v[bi].a, v[bi].c, v[bi].D, v[bi].B}]++;
  s.sump += v[bi].p;
  for (auto &z : v) {
    ll l = bv - z.l;
    if (l <= (z.D ? M1 : M0)) {
      int32_t h[5] = {z.a | z.c << 8, z.D, z.B, z.p, 0};
      k.append((char *)h, 16);
      k.append((char *)&l, 8);
    }
  }
  auto it = s.id.find(k);
  uint32_t id;
  if (it == s.id.end()) {
    id = s.key.size();
    s.id.emplace(k, id);
    s.key.push_back(k);
    s.mult.push_back(0);
  } else id = it->second;
  s.mult[id]++;
  s.pt.push_back(id);
  s.cells.insert(s.cells.end(), c, c + n);
}
struct Red {
  Shard *s;
  int shard, ns;
  ll cnt = 0;
  int px[16], py[16];
  bool seen[40][20] = {};
  int split;
  void leaf() {
    int x0 = 99, y0 = 99, x1 = -99, y1 = -99;
    for (int i = 0; i < n; i++) x0 = min(x0, px[i]), y0 = min(y0, py[i]), x1 = max(x1, px[i]), y1 = max(y1, py[i]);
    int w = x1 - x0, h = y1 - y0;
    if (w < h) return;
    u8 a[16], b[16];
    for (int i = 0; i < n; i++) a[i] = (px[i] - x0) << 4 | (py[i] - y0);
    sort(a, a + n);
    for (int k = 1; k < 8; k++) {
      if ((k & 4) && w != h) break;
      for (int i = 0; i < n; i++) {
        int x = px[i] - x0, y = py[i] - y0;
        if (k & 1) x = w - x;
        if (k & 2) y = h - y;
        if (k & 4) swap(x, y);
        b[i] = x << 4 | y;
      }
      sort(b, b + n);
      if (memcmp(b, a, n) < 0) return;
    }
    piece(a, *s);
  }
  // Redelmeier: cells with y>0 or (y==0,x>=0)
  void rec(int k, vector<pair<int, int>> &un, size_t from) { // choose next from un[from..]
    for (size_t i = from; i < un.size(); i++) {
      auto [x, y] = un[i];
      if (k == split - 1) {
        if (cnt++ % ns != shard) continue;
      }
      px[k] = x;
      py[k] = y;
      if (k + 1 == n) {
        leaf();
        continue;
      }
      size_t z = un.size();
      for (int d = 0; d < 4; d++) {
        int a = x + dx[d], b = y + dy[d];
        if (b < 0 || (b == 0 && a < 0) || seen[a + 20][b]) continue;
        seen[a + 20][b] = 1;
        un.push_back({a, b});
      }
      rec(k + 1, un, i + 1);
      while (un.size() > z) {
        seen[un.back().first + 20][un.back().second] = 0;
        un.pop_back();
      }
    }
  }
  void run() {
    split = min(n, 8);
    vector<pair<int, int>> un{{0, 0}};
    seen[20][0] = 1;
    rec(0, un, 0);
  }
};
int main(int ac, char **av) {
  if (ac < 8) {
    fprintf(stderr, "usage\n");
    return 2;
  }
  n = atoi(av[1]);
  {
    ifstream f(av[2]);
    string a;
    while (f >> a) {
      if (a == "mu") {
        f >> mu;
        continue;
      }
      int c;
      ll g;
      f >> c >> g;
      G[stoi(a)][c] = g;
    }
  }
  S = atoll(av[3]);
  M0 = atoll(av[4]);
  M1 = atoll(av[5]);
  fr = string(av[6]) == "frame";
  string out = av[7];
  int th = ac > 8 ? atoi(av[8]) : 4;
  const int NS = 64;
  vector<Shard> sh(NS);
  atomic<int> nx{0};
  vector<thread> T;
  for (int t = 0; t < th; t++)
    T.emplace_back([&] {
      int i;
      while ((i = nx++) < NS) {
        auto r = make_unique<Red>();
        r->s = &sh[i];
        r->shard = i;
        r->ns = NS;
        r->run();
      }
    });
  for (auto &t : T) t.join();
  unordered_map<string, uint32_t> id;
  vector<string> key;
  vector<ll> mult;
  ll N = 0, sp = 0;
  map<array<int, 4>, ll> H;
  FILE *fp = fopen((out + ".pieces").c_str(), "wb");
  for (auto &s : sh) {
    vector<uint32_t> mp(s.key.size());
    for (size_t i = 0; i < mp.size(); i++) {
      auto [it, nw] = id.emplace(s.key[i], key.size());
      if (nw) key.push_back(s.key[i]), mult.push_back(0);
      mp[i] = it->second;
      mult[it->second] += s.mult[i];
    }
    for (size_t i = 0; i < s.pt.size(); i++) {
      uint32_t t = mp[s.pt[i]];
      fwrite(&t, 4, 1, fp);
      fwrite(&s.cells[i * n], 1, n, fp);
    }
    N += s.pt.size();
    sp += s.sump;
    for (auto &h : s.hist) H[h.first] += h.second;
    s = Shard();
  }
  fclose(fp);
  ofstream f(out + ".types");
  f << N << " " << key.size() << "\n";
  for (size_t i = 0; i < key.size(); i++) {
    int k = key[i].size() / 24;
    f << mult[i] << " " << k << "\n";
    for (int j = 0; j < k; j++) {
      int32_t h[4];
      ll l;
      memcpy(h, &key[i][24 * j], 16);
      memcpy(&l, &key[i][24 * j + 16], 8);
      f << (h[0] & 255) << " " << (h[0] >> 8) << " " << h[1] << " " << h[2] << " " << h[3] << " " << l << "\n";
    }
  }
  ofstream h(out + ".hist");
  h << "sump " << sp << "\n";
  for (auto &x : H) h << x.first[0] << " " << x.first[1] << " " << x.first[2] << " " << x.first[3] << " " << x.second << "\n";
  printf("n=%d pieces=%lld types=%zu\n", n, N, key.size());
}
