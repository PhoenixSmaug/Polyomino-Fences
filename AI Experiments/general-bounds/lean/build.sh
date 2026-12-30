#!/bin/bash
# build.sh: builds all theorems from source, prints the main statements and checks the axioms. Started again after an interruption, it continues.
# Needs elan, Mathlib (once: `lake exe cache get`), python3, make. JJ = number of parallel processes (default 4).
cd "$(dirname "$0")"; set -e -o pipefail; mkdir -p .lake
JJ=${JJ:-4} J=2 ./b.sh Fences.GeneralAll Fences.LimitShapeAll
J=1 ./c.sh Check.lean
echo "LEAN BUILD COMPLETE"
