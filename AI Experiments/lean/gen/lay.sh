#!/bin/bash
# lay.sh n k0 N delta: pass with placements (lower bound) outside of Lean in N parts (states with k0 cells); results in tmp/lay{n}/, env J = threads
cd "$(dirname "$0")/.."; n=$1; mkdir -p tmp/lay$n; P=tmp/lay$n
[ -f Fences/Data$n.lean ] || RR=${RR:-24} python3 gen/genbig.py $n
{ echo "import Fences.ComputeLay"; echo 'set_option maxRecDepth 100000'; grep -v "^import" Fences/Data$n.lean; sed "s/NN/$n/g" gen/Lay.lean; } > $P/Main.lean
./cexe.sh $P/Main.lean $P/run || exit 1
( ulimit -v ${MEM:-12000000}; ulimit -s 1000000; export LEAN_NUM_THREADS=${J:-3}; time $P/run $P $2 $3 $4 )
