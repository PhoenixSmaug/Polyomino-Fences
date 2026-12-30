#!/bin/bash
# b1.sh Module: builds one module (called by b.sh). Files with long kernel computations use one thread.
cd "$(dirname "$0")"; m=$1; f=${m//.//}.lean; o=.lake/build/lib/lean/${m//.//}.olean; t=$(date +%s); mkdir -p $(dirname $o)
case ${m#Fences.} in
  Gu3*|Gu6*|Gu11*) export J=1;;
  K[56]*) export J=1; OPT=-DElab.async=false;;
esac
./c.sh $OPT -o $o.tmp $f > .lake/b.$m.log 2>&1 || { rm -f $o.tmp; grep -A7 error .lake/b.$m.log | head -c 3000; echo "FAILED $m"; exit 1; }
mv $o.tmp $o; echo "$(date +%T) built $m ($(($(date +%s)-t)) s)"
