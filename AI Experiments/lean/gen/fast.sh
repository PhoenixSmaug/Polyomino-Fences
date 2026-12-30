#!/bin/bash
# fast.sh n k0 N delta: fast pass over the pieces outside of Lean in N parts (states with k0 cells); results in tmp/fast{n}/, env J = threads
cd "$(dirname "$0")/.."; n=$1; mkdir -p tmp/fast$n; P=tmp/fast$n
[ -f Fences/Data$n.lean ] || RR=${RR:-24} python3 gen/genbig.py $n
{ echo "import Fences.ComputeFast"; echo 'set_option maxRecDepth 100000'; grep -v "^import" Fences/Data$n.lean; sed "s/NN/$n/g" gen/Fast.lean; } > $P/Main.lean
./cexe.sh $P/Main.lean $P/run || exit 1
( ulimit -v ${MEM:-12000000}; ulimit -s 1000000; export LEAN_NUM_THREADS=${J:-3}; time $P/run $P $2 $3 $4 )
