#!/bin/bash
# mklib.sh: compile the programs (Compute*.lean, no Mathlib) into .lake/libfences.so; c.sh/b.sh load it if LIB=1 (native_decide then runs compiled code)
R="$(cd "$(dirname "$0")"; pwd)"; T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0; mkdir -p $R/tmp; W=$(mktemp -d -p $R/tmp); F=""
$R/b.sh $(cd $R; ls Fences/Compute*.lean | sed "s,/,.,;s,.lean,,") || exit 1
for f in $R/Fences/Compute*.lean; do m=$(basename $f .lean); $R/c.sh -R $R -c $W/$m.c $f > /dev/null || exit 1; F="$F $W/$m.c"; done
$T/bin/leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o $R/.lake/libfences.so.tmp $F && mv $R/.lake/libfences.so.tmp $R/.lake/libfences.so; rm -r $W; ls -la $R/.lake/libfences.so
