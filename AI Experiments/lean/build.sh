#!/bin/bash
# build.sh [n ...]: builds the theorems for the given n (default 5..17) from source and prints their statements and axioms. Started again after an interruption, it continues.
# Needs elan, Mathlib (once: `lake exe cache get`), python3, make, g++ (n >= 10; n = 16 also Boost headers and AVX2). Time and memory: README.md. JJ = parallel processes (7), JL = threads of the fence checks (8).
cd "$(dirname "$0")"; set -e -o pipefail; export JJ=${JJ:-7} JL=${JL:-8}; mkdir -p .lake tmp; N=${@:-5 6 7 8 9 10 11 12 13 14 15 16 17}
has() { [[ " $N " == *" $1 "* ]]; }; mods() { for f in "$@"; do [ -e "$f" ] && echo Fences.$(basename $f .lean); done; }
fence() { [ -d tmp/lower-bound ] || cp -r ../lower-bound tmp/; python3 tmp/lower-bound/make_fences.py $1; }
echo "== general theorems"; JJ=6 J=2 ./b.sh Fences.FinalBig Fences.UpperParts Fences.FastUpper Fences.LowerArr Fences.LayFinal Fences.Kernel Fences.FourArc; ./mklib.sh > /dev/null
echo "== fences that are not stored: generated here, checked by Lean"
g++ -O3 -march=native -std=c++20 -pthread -o tmp/conv gen/conv.cpp
for n in 10 11 12; do if has $n && [ ! -s data/fence-$n.txt ]; then fence $n; mv tmp/lower-bound/build/fence-$n.txt data/; fi; done
for n in 13 14 15 16; do if has $n && [ ! -s data/pl-$n.txt ]; then
  if [ $n = 16 ]; then [ -d tmp/large-n ] || cp -r ../large-n tmp/; python3 tmp/large-n/run.py --explicit --threads $JL 16; f=tmp/large-n/build/f16.bin; else fence $n; f=tmp/lower-bound/build/fence-$n.txt; fi
  J=$JL tmp/conv $n 6 64 $f data/pl-$n.tmp tmp/cuts$n.txt; mv data/pl-$n.tmp data/pl-$n.txt; rm $f; fi; done
echo "== evaluations (the longest ones first)"
E=""; for n in $N; do if [ $n -le 12 ]; then E="$E Fences.N$n"; else E="$(mods Fences/H${n}_*.lean) $E $(mods Fences/[CFGKP]${n}{_*,}.lean)"; fi; done; has 5 && E="$E Fences.G5"; has 6 && E="$E Fences.G6"; has 17 && E="$E Fences.FourCases"
( for n in 16 15 14 13; do if has $n; then JJ=1 ./b.sh Fences.L$n; fi; done ) & P=$!   # the fence checks for n = 13..16, one after the other, beside the other evaluations
R=0; ./b.sh $E || R=1; wait $P || R=1; [ $R = 0 ] || { echo "BUILD FAILED"; exit 1; }
for n in $N; do ./b.sh Fences.N$n; done
echo "== statements and axioms"
if has 5 && has 6; then ./c.sh Fences/CheckKernel.lean; fi
for n in $N; do ./check.sh $n; done
echo "LEAN BUILD COMPLETE ($N)"
