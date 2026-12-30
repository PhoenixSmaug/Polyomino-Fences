#!/bin/bash
# mkfast.sh n k0 area: after gen/fast.sh: Acc{n}.lean, core break points (gen/core.sh), F{n}_i, C{n}, U{n}
cd "$(dirname "$0")/.."; n=$1; P=tmp/fast$n; de=$(python3 gen/delta.py $n); N=$(($(wc -w < $P/cuts.txt)-1)); mkdir -p tmp/parts$n
{ echo "import Fences.ComputeFast"; echo 'set_option maxRecDepth 100000'; grep -v "^import" Fences/Data$n.lean; sed "s/NN/$n/g" gen/FastAcc.lean; } > $P/Acc.lean
./cexe.sh $P/Acc.lean $P/acc && (ulimit -s 1000000; $P/acc $P $N $de > Fences/Acc$n.lean) || exit 1
gen/core.sh $n ${DIV:-40} || exit 1
python3 gen/mkfast.py $n $2 $de $3
