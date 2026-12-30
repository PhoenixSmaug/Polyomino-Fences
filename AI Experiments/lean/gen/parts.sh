#!/bin/bash
# parts.sh n d N: runs the pass over the pieces outside of Lean in N parts (ancestors with n - d cells); results in tmp/parts{n}/, env J = threads
cd "$(dirname "$0")/.."; n=$1; mkdir -p tmp/parts$n; P=tmp/parts$n
python3 gen/genbig.py $n
{ echo "import Fences.ComputeTree"; echo 'set_option maxRecDepth 100000'; grep -v "^import" Fences/Data$n.lean; sed "s/NN/$n/g" gen/Parts.lean; } > $P/Main.lean
./cexe.sh $P/Main.lean $P/run || exit 1
( ulimit -v ${MEM:-12000000}; ulimit -s 1000000; export LEAN_NUM_THREADS=${J:-8}; time $P/run $P $2 $3 )
