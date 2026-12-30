#!/bin/bash
# b.sh Module ...: builds the modules and everything they import into .lake/build; independent modules at the same time (JJ processes, default 6). Up-to-date files are skipped,
# so after an interruption the same command continues. Prints OK at the end, or FAILED and a nonzero exit status.
cd "$(dirname "$0")"; mkdir -p .lake; M=$(mktemp -p .lake mk.XXXX); trap 'rm -f $M' EXIT
python3 - "$@" > $M <<'P'
import re, sys
O = '.lake/build/lib/lean/'; seen = {}; path = lambda m: m.replace('.', '/')
def visit(m):
    if m in seen: return
    s = open(path(m) + '.lean').read(); seen[m] = None
    d = re.findall(r'^import (Fences[\w.]*)', s, re.M)
    for x in d: visit(x)
    seen[m] = d, re.findall(r'include_str "\.\./([^"]+)', s)
for m in sys.argv[1:]: visit(m)
print('all:', *[f'{O}{path(m)}.olean' for m in seen], '\n')
for m, (d, inc) in seen.items():
    print(f"{O}{path(m)}.olean: {path(m)}.lean", *[f'{O}{path(x)}.olean' for x in d], *inc, f'\n\t@./b1.sh {m}\n')
P
make -s -k -j ${JJ:-6} -f $M all && echo OK
