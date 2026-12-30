#!/usr/bin/env python3
"""mkparts.py n d area [group]: (untrusted) reads tmp/parts{n}/ (gen/parts.sh) and writes the Lean files of the upper bound in parts:
Acc{n}.lean (results after each part), P{n}_{i}.lean (one evaluation each), C{n}.lean (core intervals), U{n}.lean (the bound).
group = number of parts of gen/parts.sh per Lean file. Needs gen/core{n}.txt; for the first run (before gen/core.sh) any two numbers will do."""
import sys, os, glob
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
n, d, area = map(int, sys.argv[1:4]); grp = int(sys.argv[4]) if len(sys.argv) > 4 else 1
D = f'tmp/parts{n}'; cuts = [int(x) for x in open(f'{D}/cuts.txt').read().split()]; N = len(cuts) - 1
acc = None; states = []
for i in range(N):
    L = open(f'{D}/{i}.txt').read().splitlines()
    dd, gm, out = int(L[0]), int(L[1]), [int(x) for x in L[2].split()]
    tys = [(int(t[0]), ' '.join(t[1:])) for t in (l.split() for l in L[3:])]
    if acc is None: acc = [dict(), 0, [0] * len(out), 0]
    for m, o in tys: acc[0][o] = acc[0].get(o, 0) + m          # insertion order = order of `bump`
    acc[1] += dd; acc[2] = [x + y for x, y in zip(acc[2], out)]; acc[3] += gm
    if (i + 1) % grp == 0 or i == N - 1: states.append((cuts[i + 1], [dict(acc[0]), acc[1], list(acc[2]), acc[3]]))
def tup(o): t = o.split(); return '[' + ', '.join('⟨%s⟩' % ', '.join(t[i:i+5]) for i in range(0, len(t), 5)) + ']'
def lit(a): return '⟨[' + ',\n  '.join(f'({m}, {tup(o)})' for o, m in a[0].items()) + f'],\n  {a[1]}, {a[2]}, {a[3]}⟩'
M = len(states)
print(f'n = {n}: {M} parts, {len(states[-1][1][0])} types, {sum(states[-1][1][0].values())} pieces')
for f in glob.glob(f'Fences/P{n}_*.lean'): os.remove(f)
with open(f'Fences/Acc{n}.lean', 'w') as f:
    f.write(f'import Fences.ComputeTree\nimport Fences.Data{n}\n\n/-! Results of the pass over the pieces after each part, n = {n}, written by gen/mkparts.py. Nothing in this file has to be trusted. -/\n\nnamespace Fences.Data{n}\n\n')
    for i, (q, a) in enumerate(states): f.write(f'def a{i+1} : Acc := {lit(a)}\n\n')
    f.write(f'end Fences.Data{n}\n')
prev = 0
for i, (q, a) in enumerate(states):
    a0 = 'B.init' if i == 0 else f'a{i}'
    open(f'Fences/P{n}_{i+1}.lean', 'w').write(f'''import Fences.Acc{n}

/-! Part {i+1} of {M} of the pass over the pieces, n = {n} (`native_decide`; build with LIB=1). -/

namespace Fences.Data{n}
theorem part_{i+1} : partOK B {n} {d} {prev} {q} {a0} a{i+1} = true := by native_decide
end Fences.Data{n}
'''); prev = q
br = ', '.join(open(f'gen/core{n}.txt').read().split())          # break points found by gen/core.sh
open(f'Fences/C{n}.lean', 'w').write(f'''import Fences.Acc{n}

/-! The core intervals and the conditions on the parameters, n = {n} (`native_decide`; build with LIB=1). -/

namespace Fences.Data{n}
/-- the same data with the break points of the core -/
def BC : BigData := {{ B with core := [{br}] }}
theorem fin : finOK BC {n} a{M} = true := by native_decide
theorem ancestors : (repsF ({n} - {d})).length ≤ {prev} := by native_decide
theorem core : coreOK BC a{M} = true := by native_decide
end Fences.Data{n}
''')
s = 'reached_zero B %d %d' % (n, d)
steps = ''.join(f'  have h{i+1} := h{i}.step (by norm_num) part_{i+1}\n' for i in range(M))
open(f'Fences/U{n}.lean', 'w').write(f'import Fences.UpperParts\nimport Fences.C{n}\n' + ''.join(f'import Fences.P{n}_{i+1}\n' for i in range(M)) + f'''
/-! The upper bound for n = {n} from {M} parts. -/

namespace Fences.Data{n}
theorem upper {{F : Finset (Finset Cell)}} (hF : IsFence {n} F) {{R : Finset Cell}} (hR : IsRegion F R) : R.card < {area + 1} := by
  have h0 := {s}
{steps}  exact upper_bound_parts (by norm_num) (by norm_num) (h{M}.congr (B' := BC) rfl rfl rfl rfl) ancestors fin core hF hR
end Fences.Data{n}
''')
