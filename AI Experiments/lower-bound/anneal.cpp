// anneal types.txt runs seed T0 T1 iterations out.txt      (deterministic: the result depends only on the arguments)
// Simulated annealing for the polygon model: x[t][c] pieces of type t use vector class c, n[s] vectors point in direction ("slot") s.
// The slots are sorted by angle; the value is  8 (area of the convex polygon) - sum p,  updated exactly from the counts.
// A move transfers one vector each between two to four pairs of slots such that the vectors still add up to zero and one corner stays in every quadrant.
// Output: "A8 <8 area>", lines "S x y arc a c D count" (slots in order, doubled coordinates) and "X type a c D p count" (use of the types).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct S {
  int x, y, run, cl, cor;
  double key;
};
struct U {
  int p, q, dx, dy, dc;
};
struct O {
  int c, p;
  ll l;
};
int main(int ac, char **av) {
  ifstream f(av[1]);
  const int runs = atoi(av[2]);
  mt19937_64 R(atoi(av[3]));
  double T0 = atof(av[4]), T1 = atof(av[5]);
  ll IT = atof(av[6]);
  string out = av[7];
  ll N;
  int nt;
  f >> N >> nt;
  map<array<int, 3>, int> M;
  vector<array<int, 3>> C;
  vector<vector<O>> r(nt);
  vector<ll> mu(nt);
  for (int t = 0; t < nt; t++) {
    int k;
    f >> mu[t] >> k;
    while (k--) {
      int a, c, D, B, p;
      ll l;
      f >> a >> c >> D >> B >> p >> l;
      if (D == 0 ? a == 0 : (c == 0 || abs(D) > 1)) continue;
      array<int, 3> z{a, c, D};
      if (!M.count(z)) {
        M[z] = C.size();
        C.push_back(z);
      }
      int id = M[z];
      bool h = 0;
      for (auto &o : r[t])
        if (o.c == id) {
          h = 1;
          if (p < o.p) o.p = p, o.l = l;
        }
      if (!h) r[t].push_back({id, p, l});
    }
  }
  int nc = C.size();
  vector<S> s;
  for (int c = 0; c < nc; c++)
    for (int k = 0; k < 4; k++)
      for (int m = 0; m < 2; m++) {
        int x = C[c][0], y = C[c][1], D = C[c][2];
        if (D == -1) y = -y;
        if (m) {
          if (D == 0) {
            if (!y) continue;
            y = -y;
          } else {
            if (x == abs(y)) continue;
            if (D == 1) swap(x, y);
            else {
              int z = x;
              x = -y;
              y = -z;
            }
          }
        }
        double key;
        if (D == 0) key = k * 100 + atan2(y, x);
        else if (D == 1) key = k * 100 + 10 + atan2(y, x);
        else key = k * 100 + 10 + atan2(y, x) + M_PI / 2; // D=-1 leaves frame k+1 towards k: sits after run k
        int kk = D == -1 ? (k + 1) % 4 : k;
        for (int t = 0; t < kk; t++) {
          int z = x;
          x = -y;
          y = z;
        }
        s.push_back({x, y, k, c, D, key});
      }
  stable_sort(s.begin(), s.end(), [](const S &a, const S &b) { return a.key < b.key; });
  int m = s.size();
  vector<vector<ll>> K(m, vector<ll>(m));
  for (int i = 0; i < m; i++)
    for (int j = 0; j < m; j++)
      if (i != j && s[i].key != s[j].key) K[i][j] = (i < j ? 1 : -1) * (s[i].x * s[j].y - s[i].y * s[j].x);
  vector<vector<vector<int>>> cm(nc, vector<vector<int>>(nc));
  for (int t = 0; t < nt; t++)
    for (auto &a : r[t])
      for (auto &b : r[t])
        if (a.c != b.c) cm[a.c][b.c].push_back(t);
  vector<vector<int>> pc(nt, vector<int>(nc, 1 << 29));
  vector<vector<ll>> lo(nt, vector<ll>(nc, 1LL << 50));
  for (int t = 0; t < nt; t++)
    for (auto &o : r[t]) pc[t][o.c] = o.p, lo[t][o.c] = o.l;
  int w[4] = {1, 8, 64, 512};
  auto code = [&](int dx, int dy, int dc) { return ((ll)(dx + 200) * 1000 + dy + 200) * 100000 + dc + 50000; };
  vector<U> u;
  unordered_map<ll, vector<int>> H;
  vector<vector<int>> from(m), same(m);
  for (int p = 0; p < m; p++)
    for (int q = 0; q < m; q++)
      if (p != q && (s[p].cl == s[q].cl || !cm[s[p].cl][s[q].cl].empty())) {
        U t{p, q, s[q].x - s[p].x, s[q].y - s[p].y, s[q].cor * w[s[q].run] - s[p].cor * w[s[p].run]};
        H[code(t.dx, t.dy, t.dc)].push_back(u.size());
        from[p].push_back(u.size());
        if (s[p].cl == s[q].cl) same[p].push_back(u.size());
        u.push_back(t);
      }
  fprintf(stderr, "types %d classes %d slots %d unit moves %zu\n", nt, nc, m, u.size());
  vector<vector<int>> sl(nc);
  for (int p = 0; p < m; p++) sl[s[p].cl].push_back(p);
  vector<int> multi, dg;
  for (int t = 0; t < nt; t++) {
    int z = 0;
    for (auto &o : r[t]) {
      if (C[o.c][2] == 0) z++;
      if (C[o.c][2] == 1 && C[o.c][0] == C[o.c][1]) dg.push_back(t);
    }
    if (z > 1) multi.push_back(t);
  }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  ll best = LLONG_MIN;
  int rs = 0, fail = 0;
  while (rs - fail < runs) {
    rs++;
    vector<ll> n(m);
    vector<vector<ll>> x(nt, vector<ll>(nc));
    ll pen = 0, sx = 0, sy = 0;
    for (int t = 0; t < nt; t++) {
      int b = -1;
      for (auto &o : r[t])
        if (C[o.c][2] == 0 && (b < 0 || o.l < lo[t][b])) b = o.c;
      if (b < 0) {
        puts("type without D=0");
        return 1;
      }
      x[t][b] = mu[t];
    }
    auto mv1 = [&](int t, int b) {
      vector<int> h;
      for (auto &o : r[t])
        if (x[t][o.c] > 0 && C[o.c][2] == 0) h.push_back(o.c);
      if (h.empty()) return false;
      int a = h[R() % h.size()];
      x[t][a]--;
      x[t][b]++;
      return true;
    };
    int cc = 0, gd = 0;
    while (cc < 4 && gd++ < 1000) {
      int t = dg[R() % dg.size()];
      vector<int> q;
      for (auto &o : r[t])
        if (C[o.c][2] == 1 && C[o.c][0] == C[o.c][1]) q.push_back(o.c);
      if (mv1(t, q[R() % q.size()])) cc++;
    }
    if (!multi.empty())
      for (int z = rs % 5; z--;) {
        int t = multi[R() % multi.size()];
        vector<int> q;
        for (auto &o : r[t])
          if (C[o.c][2] == 0) q.push_back(o.c);
        mv1(t, q[R() % q.size()]);
      }
    int dk = 0;
    for (int c = 0; c < nc; c++) {
      ll k = 0;
      for (int t = 0; t < nt; t++) k += x[t][c], pen += x[t][c] * (x[t][c] ? pc[t][c] : 0);
      auto v = sl[c];
      if (C[c][2] == 1) {
        while (k--) {
          for (int p : v)
            if (s[p].run == dk) {
              n[p]++;
              break;
            }
          dk++;
        }
        continue;
      }
      shuffle(v.begin(), v.end(), R);
      for (size_t i = 0; i < v.size(); i++) n[v[i]] = k / v.size() + (i < k % v.size());
    }
    for (int p = 0; p < m; p++) sx += n[p] * s[p].x, sy += n[p] * s[p].y;
    ll gu = 0;
    while ((sx || sy) && gu++ < 200000) {
      int p = R() % m;
      if (!n[p] || same[p].empty()) continue;
      U &t = u[same[p][R() % same[p].size()]];
      if (t.dc) continue;
      ll a = llabs(sx) + llabs(sy), b = llabs(sx + t.dx) + llabs(sy + t.dy);
      if (b < a || R() % 50 == 0) {
        n[t.p]--;
        n[t.q]++;
        sx += t.dx;
        sy += t.dy;
      }
    }
    if (sx || sy) {
      fail++;
      continue;
    }
    vector<ll> g(m);
    ll F = 0;
    for (int p = 0; p < m; p++) {
      for (int q = 0; q < m; q++) g[p] += K[p][q] * n[q];
      F += g[p] * n[p];
    }
    F /= 2;
    ll cur = F - pen, rb = cur;
    vector<ll> bn;
    vector<vector<ll>> bx;
    bool dirty = 0;
    for (ll it = 0; it < IT; it++) {
      double T = 8 * T0 * pow(T1 / T0, double(it) / IT);
      U *mv[4];
      int k = 0, ty[4];
      auto pick = [&] {
        int p, tr = 0;
        do p = R() % m;
        while (!n[p] && ++tr < 30);
        if (!n[p]) return false;
        auto &fr = (R() & 1) && !same[p].empty() ? same[p] : from[p];
        if (fr.empty()) return false;
        mv[k++] = &u[fr[R() % fr.size()]];
        return true;
      };
      if (!pick()) continue;
      if (R() % 3 && !pick()) continue;
      if (k == 2 && R() % 2 && !pick()) continue;
      int dx = 0, dy = 0, dc = 0;
      for (int a = 0; a < k; a++) dx -= mv[a]->dx, dy -= mv[a]->dy, dc -= mv[a]->dc;
      if (dx || dy || dc) {
        if (abs(dx) > 190 || abs(dy) > 190) continue;
        auto h = H.find(code(dx, dy, dc));
        if (h == H.end()) continue;
        mv[k++] = &u[h->second[R() % h->second.size()]];
      }
      bool good = 1;
      for (int a = 0; a < k; a++) {
        n[mv[a]->p]--;
        n[mv[a]->q]++;
      }
      for (int a = 0; a < k; a++)
        if (n[mv[a]->p] < 0) good = 0;
      int done = 0;
      ll dp = 0;
      for (; done < k && good; done++) {
        int A = s[mv[done]->p].cl, B = s[mv[done]->q].cl;
        ty[done] = -1;
        if (A != B) {
          auto &v = cm[A][B];
          int t = -1;
          for (int tr = 0; tr < 12; tr++) {
            int z = v[R() % v.size()];
            if (x[z][A] > 0) {
              t = z;
              break;
            }
          }
          if (t < 0) {
            good = 0;
            break;
          }
          ty[done] = t;
          x[t][A]--;
          x[t][B]++;
          dp += pc[t][B] - pc[t][A];
        }
      }
      if (good) {
        int P[8], sg[8];
        ll dF = 0;
        for (int a = 0; a < k; a++) {
          P[2 * a] = mv[a]->p;
          sg[2 * a] = -1;
          P[2 * a + 1] = mv[a]->q;
          sg[2 * a + 1] = 1;
        }
        for (int a = 0; a < 2 * k; a++) {
          dF += sg[a] * g[P[a]];
          for (int b = 0; b < a; b++) dF += sg[a] * sg[b] * K[P[a]][P[b]];
        }
        ll d = dF - dp;
        if (d >= 0 || (R() >> 11) * 0x1p-53 < exp(d / T)) {
          for (int a = 0; a < 2 * k; a++) {
            auto &Kr = K[P[a]];
            int z = sg[a];
            for (int q = 0; q < m; q++) g[q] += z * Kr[q];
          }
          F += dF;
          pen += dp;
          cur += d;
          rb = max(rb, cur);
          if (cur > best) {
            best = cur;
            bn = n;
            bx = x;
            dirty = 1;
          }
          continue;
        }
      }
      for (int a = 0; a < done; a++)
        if (ty[a] >= 0) {
          x[ty[a]][s[mv[a]->p].cl]++;
          x[ty[a]][s[mv[a]->q].cl]--;
        }
      for (int a = 0; a < k; a++) {
        n[mv[a]->p]++;
        n[mv[a]->q]--;
      }
    }
    if (dirty) {
      ofstream o(out);
      o << "A8 " << best << "\n";
      for (int p = 0; p < m; p++)
        if (bn[p])
          o << "S " << s[p].x << " " << s[p].y << " " << (s[p].run + (s[p].cor < 0)) % 4 << " " << C[s[p].cl][0] << " "
            << C[s[p].cl][1] << " " << C[s[p].cl][2] << " " << bn[p] << "\n";
      for (int t = 0; t < nt; t++)
        for (int c = 0; c < nc; c++)
          if (bx[t][c])
            o << "X " << t << " " << C[c][0] << " " << C[c][1] << " " << C[c][2] << " " << pc[t][c] << " " << bx[t][c] << "\n";
    }
    printf("t=%.0f rs=%d fail=%d run best %.3Lf end %.3Lf overall %.3Lf\n", el(), rs, fail, rb / 8.L, cur / 8.L, best / 8.L);
    fflush(stdout);
  }
  printf("end rs=%d fail=%d\n", rs, fail);
}
