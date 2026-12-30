#!/bin/bash
# cexe.sh Main.lean out : compile a program that imports only Fences.Compute*
R="$(cd "$(dirname "$0")"; pwd)"
T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0; W=$(mktemp -d -p $R/tmp); F=""
$R/b.sh $(cd $R; ls Fences/Compute*.lean | sed "s,/,.,;s,.lean,,") | grep -v "^OK" >&2
for f in $R/Fences/Compute*.lean; do m=$(basename $f .lean); $R/c.sh -c $W/$m.c $f >/dev/null || exit 1; F="$F $W/$m.c"; done
cp "$1" $W/Main.lean; $R/c.sh -R $W -c $W/main.c $W/Main.lean || exit 1
$T/bin/leanc -O3 -o "$2" $F $W/main.c; rm -r $W
