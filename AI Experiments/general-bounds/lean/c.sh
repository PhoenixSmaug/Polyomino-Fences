#!/bin/bash
# c.sh File.lean [lean options]: check one file. Limit of 16 GB of address space (MEM); the files that import all of Mathlib need it, the memory in use is much smaller.
R="$(cd "$(dirname "$0")"; pwd)"; T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
LP=$R/.lake/build/lib/lean; for p in $R/.lake/packages/*/; do LP=$LP:${p}.lake/build/lib/lean; done
ulimit -v ${MEM:-16777216}; ulimit -s ${ST:-8192}; export LEAN_PATH=$LP LEAN_NUM_THREADS=${J:-3}
[ -n "$LIB" ] && X="--load-dynlib=$R/.lake/libfences.so"
exec $T/bin/lean $X -s ${ST:-8192} -j${J:-3} "$@"
