#!/bin/sh
# Runs all quick checks (about 2 to 3 minutes, one thread, below 1 GB). Exit status 0 only if every check passes.  "run_checks.sh full" adds the long ones.
set -eu
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
export PYTHONDONTWRITEBYTECODE=1
g++ -O2 -o "$B/slots" slots.cpp
g++ -O2 -frounding-math -o "$B/pathsums" pathsums.cpp
g++ -O2 -std=c++17 -o "$B/strip" strip.cpp
g++ -O2 -o "$B/exact" exact.cpp
g++ -O2 -o "$B/mc" mc.cpp
g++ -O2 -o "$B/harmonics" harmonics.cpp
g++ -O2 -fopenmp -o "$B/fourpoint" fourpoint.cpp
g++ -O2 -fopenmp -o "$B/tailmoments" tailmoments.cpp
g++ -O2 -pthread -o "$B/pairs" pairs.cpp
g++ -O2 -std=c++17 -shared -fPIC -o "$B/libxfer.so" xfer.cpp; export XFER_LIB="$B/libxfer.so"
step() { echo "== $*"; "$@"; }
step python3 constants.py
step python3 options_test.py
step python3 balance_test.py
step python3 slopes.py 130
step python3 clean_test.py
step python3 contact_test.py 8
step python3 tie_test.py
step python3 residue_test.py
step python3 ring_test.py 9 G
step python3 ring_test.py 10 L
step python3 growth_test.py
step python3 cut_test.py
step python3 upper25.py
step python3 chain_test.py
mkdir "$B/fronts"; for n in 8 9 10 11 12; do step "$B/exact" $n "$B/fronts/fronts$n.txt"; sort "$B/fronts/fronts$n.txt" > "$B/x"; sort data/fronts$n.txt | cmp - "$B/x"; done
echo "ok    fronts recomputed for n = 8..12"
step python3 psi.py
"$B/mc" 10 1 20 20000 50 "$B/m10"; awk '{ s += sqrt($1) / 2 } END { m = s / NR; if (m < 5.95 || m > 5.99) exit 1; print "ok    Markov chain, n = 10: mean longest vector " m " (exact 5.97072 over the free pieces)" }' "$B/m10"
step python3 large_n.py
step python3 bounds_table.py
step python3 fit.py
step python3 strip_check.py "$B/strip"
step python3 holes_test.py
step python3 -s nonreal_test.py
step python3 -s cylinder_test.py
step python3 -s ising_test.py
compare() { cat > "$B/new"; head -n "$(wc -l < "$B/new")" "$1" | cmp - "$B/new"; }          # the smaller run is the beginning of the stored table
"$B/harmonics" 14 | compare data/harmonics20.txt; "$B/fourpoint" 14 1 | compare data/fourpoint20.txt; "$B/tailmoments" 14 1 | compare data/tail17.txt; "$B/pairs" 14 1 | compare data/pairs21.txt
echo "ok    harmonics, four-point sums, tail moments and pairs of cells recomputed for n <= 14"
step python3 -s levels.py table
python3 -s levels.py 0 12 12 0.1,0.2 0 0 10 | sed 's/ *\[.*//' > "$B/l1"; grep "L 12 .* z 0.[12] .* mom 0:" data/levels-ax.txt | sed 's/ *\[.*//' | cmp - "$B/l1"; echo "ok    levels recomputed for the axial direction, width 12, z = 0.1, 0.2"
step python3 boost_table.py 0.2
if [ "${1:-}" = full ]; then
  "$B/harmonics" 17 | compare data/harmonics20.txt; "$B/fourpoint" 17 1 | compare data/fourpoint20.txt; "$B/tailmoments" 17 1 | compare data/tail17.txt; "$B/pairs" 17 1 | compare data/pairs21.txt
  echo "ok    the same for n <= 17"
  step python3 boost_table.py
  step python3 contact_test.py 9
  for n in 13 14; do step "$B/exact" $n "$B/fronts/fronts$n.txt"; sort "$B/fronts/fronts$n.txt" > "$B/x"; sort data/fronts$n.txt | cmp - "$B/x"; done
  "$B/slots" 18 > "$B/s18"; cmp "$B/s18" data/slots18.txt; echo "ok    slot table recomputed for up to 18 cells"
  step python3 upper_table.py "$B/pathsums" "$B/slots" 70 -t "$B/U"; cmp "$B/U" data/upper70.txt
else
  step python3 upper_table.py "$B/pathsums" "$B/slots" 30
fi
echo "EVERYTHING PASSED"
