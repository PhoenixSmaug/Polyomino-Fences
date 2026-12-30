#!/bin/bash
# b1.sh Module: builds one module (called by b.sh). The evaluations with native_decide load the compiled library of mklib.sh and need a large stack.
cd "$(dirname "$0")"; m=$1; f=${m//.//}.lean; o=.lake/build/lib/lean/${m//.//}.olean; t=$(date +%s); mkdir -p $(dirname $o)
case ${m#Fences.} in
  L1[3-6]|Control*) export LIB=1 ST=65536 MEM=16000000 J=${JL:-8};;                                    # fence checks (13..16): several threads in one process
  [CFGHKP]1[3-7]*) export LIB=1 ST=1000000 MEM=14000000 J=1;;
  [LNU]1[0-7]|[LU]9|N[5-9]|FourCases) export LIB=1 MEM=14000000 J=1;;
  K[56]*) export J=1; OPT=-DElab.async=false;;
esac
./c.sh $OPT -o $o.tmp $f > .lake/b.$m.log 2>&1 || { rm -f $o.tmp; grep -A7 error .lake/b.$m.log | head -c 3000; echo "FAILED $m"; exit 1; }
mv $o.tmp $o; echo "$(date +%T) built $m ($(($(date +%s)-t)) s)"
