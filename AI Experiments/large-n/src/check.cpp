// check certificate.txt T [-v]
// STEP 2 of the upper bound (paper, one-arc bound, Section 5). The certificate contains pairs of lines
//     M <8 sum Delta> <a c m> <a c m> ...        a multiset (doubled classes), as written by multisets.cpp
//     L <lambda_1> <lambda_2> ...                integer multipliers, one per class of slope < 1 after cutting parallel vectors
// and a last line "END <number of multisets>". For each multiset, the program computes V(lambda) and tests 4 V > budget (see one_arc.h).
// Exit code 0 and "ALL EXCLUDED" if and only if every multiset is excluded for the target T.
#include <fstream>
#include "one_arc.h"
using namespace std;

int main(int argc, char **argv) {
  REQUIRE(argc >= 3);
  ifstream f(argv[1]);
  REQUIRE(bool(f));
  const Int T = parse_int(argv[2]);
  const bool verbose = argc > 3;
  string multiset_line, line;
  int number = 0, excluded = 0;
  bool ended = false;
  while (getline(f, line)) {
    REQUIRE(!ended && line.size() > 2);
    if (line[0] == 'E') { istringstream s(line); string w; int k = -1; s >> w >> k; REQUIRE(k == number && multiset_line.empty()); ended = true; continue; }
    if (line[0] == 'M') { REQUIRE(multiset_line.empty()); multiset_line = line.substr(2); continue; }
    REQUIRE(line[0] == 'L' && !multiset_line.empty());
    vector<ll> lambda;
    { istringstream s(line.substr(2)); ll v; while (s >> v) { REQUIRE(llabs(v) < (1LL << 40)); lambda.push_back(v); } REQUIRE(s.eof()); }
    const Problem p(multiset_line, T);
    multiset_line.clear();
    number++;
    if (p.budget < 0) { excluded++; if (verbose) printf("%d: F + Delta < T\n", number); continue; }
    const ll V = p.V(lambda);
    const bool ok = V == NO_PATH || 4 * (Int)V > p.budget;
    excluded += ok;
    if (verbose && V == NO_PATH) printf("%d: F + Delta - T = %.4f, no path within the budget: excluded\n", number, p.cells(p.budget));
    else if (verbose) printf("%d: F + Delta - T = %.4f, V = %.4f: %s\n", number, p.cells(p.budget), p.cells(4.0 * V), ok ? "excluded" : "NOT excluded");
  }
  REQUIRE(ended);
  printf("T=%s: %d multisets, %d excluded: %s\n", to_str(T).c_str(), number, excluded, number == excluded ? "ALL EXCLUDED" : "NOT ALL EXCLUDED");
  return number == excluded ? 0 : 1;
}
