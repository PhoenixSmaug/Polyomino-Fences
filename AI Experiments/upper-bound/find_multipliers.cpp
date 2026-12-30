// find_multipliers multisets.txt T certificate.txt [iterations]
// Finds good multipliers lambda by subgradient ascent and writes the certificate for check.cpp. NOT part of the proof: any integers are valid.
#include <fstream>
#include "one_arc.h"
using namespace std;

int main(int argc, char **argv) {
  REQUIRE(argc >= 4);
  ifstream f(argv[1]);
  REQUIRE(bool(f));
  const ll T = atoll(argv[2]);
  const int iterations = argc > 4 ? atoi(argv[4]) : 600;
  ofstream out(argv[3]);
  string line;
  int number = 0, open = 0;
  bool done = false;
  while (getline(f, line)) {
    if (line.rfind("DONE", 0) == 0) { REQUIRE(atoi(line.c_str() + 5) == number); done = true; break; }
    const Problem p(line, T);
    const int r = p.cls.size();
    vector<ll> lambda(r, 0), best = lambda, e;
    ll V = -NO_PATH;
    double step = 1;
    int failures = 0;
    if (p.budget >= 0) for (int it = 0; it <= iterations; it++) {
      const ll v = p.V(lambda, &e);
      if (v > V) { V = v; best = lambda; failures = 0; }
      else if (++failures >= 8) { step *= .6; failures = 0; lambda = best; p.V(lambda, &e); }
      if (V == NO_PATH || 4 * (Int)V > (Int)p.budget + p.budget / 200) break;    // excluded, with a small margin
      double norm = 0;
      for (int j = 0; j < r; j++) norm += (double)e[j] * e[j] * p.ds[j];
      if (norm <= 0) break;
      const double s = step * .05 * p.budget / 4 / norm;
      for (int j = 0; j < r; j++) lambda[j] += llround(s * e[j] * p.ds[j]);
    }
    number++;
    open += p.budget >= 0 && V != NO_PATH && 4 * (Int)V <= p.budget;
    out << "M " << line << "\nL";
    for (ll v : best) out << " " << v;
    out << "\n";
  }
  REQUIRE(done);
  out << "END " << number << "\n";
  out.close();
  REQUIRE(bool(out));
  printf("T=%lld: %d multisets, %d without a sufficient multiplier\n", T, number, open);
}
