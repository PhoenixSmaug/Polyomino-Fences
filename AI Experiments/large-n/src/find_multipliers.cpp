// find_multipliers multisets.txt T certificate.txt [iterations [earlier certificate]]
// Finds good multipliers lambda by subgradient ascent and writes the certificate for check.cpp. NOT part of the proof: any integers are valid.
#include <atomic>
#include <fstream>
#include <thread>
#include "one_arc.h"
using namespace std;

int main(int argc, char **argv) {
  REQUIRE(argc >= 4);
  ifstream f(argv[1]);
  REQUIRE(bool(f));
  const Int T = parse_int(argv[2]);
  const int iterations = argc > 4 ? atoi(argv[4]) : 600;
  ofstream out(argv[3]);
  string line;
  int number = 0, open = 0;
  bool done = false;
  // start values: multipliers of an earlier certificate (argument 5) for the same vectors
  auto vectors = [](const string &l) { return l.substr(l.find(' ')); };
  map<string, vector<ll>> old;
  if (argc > 5) { ifstream p(argv[5]); string m; while (getline(p, line)) { if (line[0] == 'M') m = vectors(line.substr(2)); if (line[0] == 'L') { istringstream s(line.substr(2)); vector<ll> v; ll z; while (s >> z) v.push_back(z); old[m] = v; } } }
  vector<string> lines;
  while (getline(f, line)) { if (line.rfind("DONE", 0) == 0) { REQUIRE(atoi(line.c_str() + 5) == (int)lines.size()); done = true; break; } lines.push_back(line); }
  vector<string> result(lines.size()); atomic<size_t> next{0}; atomic<int> bad{0};
  auto work = [&] { size_t i; while ((i = next++) < lines.size()) {
    const Problem p(lines[i], T);
    const int r = p.cls.size();
    vector<ll> lambda(r, 0), e;
    auto it0 = old.find(vectors(lines[i])); if (it0 != old.end() && (int)it0->second.size() == r) lambda = it0->second;
    vector<ll> best = lambda;
    ll V = -NO_PATH; double step = 1; int failures = 0;
    if (p.budget >= 0) for (int it = 0; it <= iterations; it++) {
      const ll v = p.V(lambda, &e);
      if (v > V) { V = v; best = lambda; failures = 0; }
      else if (++failures >= 8) { step *= .6; failures = 0; lambda = best; p.V(lambda, &e); }
      if (V == NO_PATH || 4 * (Int)V > (Int)p.budget + p.budget / 200) break;
      if (step < 1e-4) break;
      double norm = 0;
      for (int j = 0; j < r; j++) norm += (double)e[j] * e[j] * p.ds[j];
      if (norm <= 0) break;
      const double s = step * .05 * p.budget / 4 / norm;
      for (int j = 0; j < r; j++) lambda[j] += llround(s * e[j] * p.ds[j]);
    }
    bad += p.budget >= 0 && V != NO_PATH && 4 * (Int)V <= p.budget;
    string z = "M " + lines[i] + "\nL"; for (ll v : best) z += " " + to_string(v);
    result[i] = z + "\n";
  } };
  vector<thread> th; for (int k = 0, nt = getenv("NT") ? atoi(getenv("NT")) : 4; k < nt; k++) th.emplace_back(work);
  for (auto &x : th) x.join();
  for (auto &z : result) out << z;
  number = lines.size(); open = bad;
  REQUIRE(done);
  out << "END " << number << "\n";
  out.close();
  REQUIRE(bool(out));
  printf("T=%s: %d multisets, %d without a sufficient multiplier\n", to_str(T).c_str(), number, open);
}
