#!/usr/bin/env python3
"""mkfast.py n k0 delta area: (untrusted) Lean files from tmp/fast{n}/ : F{n}_{i}.lean (parts), C{n}.lean (scores, core), U{n}.lean (the upper bound)"""
import sys,os,glob
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
n,k0,de,area=map(int,sys.argv[1:5]); D=f'tmp/fast{n}'; cuts=[int(x) for x in open(D+'/cuts.txt').read().split()]; N=len(cuts)-1
for f in glob.glob(f'Fences/F{n}_*.lean')+glob.glob(f'Fences/P{n}_*.lean'): os.remove(f)
def tup(t): return '['+', '.join('⟨%s⟩'%', '.join(t[i:i+5]) for i in range(0,len(t),5))+']'
for i in range(N):
    L=open(f'{D}/{i}.txt').read().splitlines()
    ty=',\n  '.join(f'({tup(t[1:])}, {t[0]})' for t in (l.split() for l in L[1:]))
    open(f'Fences/F{n}_{i+1}.lean','w').write(f'''import Fences.ComputeFast
import Fences.Data{n}

/-! Part {i+1} of {N} of the fast pass over the pieces, n = {n} (`native_decide`; build with LIB=1). The literal need not be trusted. -/

namespace Fences.Data{n}
def r{i+1} : Fast.Res := ([{ty}], {L[0]})
theorem part_{i+1} : Fast.partF B.P.L B.A {de} {n} {k0} {cuts[i]} {cuts[i+1]} r{i+1} = true := by native_decide
end Fences.Data{n}
''')
NC=len(open(f'gen/core{n}.txt').read().split())-1
imp=''.join(f'import Fences.F{n}_{i+1}\n' for i in range(N)); rs='['+', '.join(f'r{i+1}' for i in range(N))+']'
open(f'Fences/C{n}.lean','w').write(f'''import Fences.Acc{n}
{imp}
/-! Scores of the types, conditions on the parameters, core intervals, n = {n} (`native_decide`; build with LIB=1). -/

namespace Fences.Data{n}
def rs : List Fast.Res := {rs}
theorem fin : Fast.finF B {n} {de} rs a1 = true := by native_decide
theorem states : (Fast.genS {k0} Fast.start).length ≤ {cuts[-1]} := by native_decide
theorem core_len : (pairs B.core).length = {NC} := by native_decide
end Fences.Data{n}
''')
for f in glob.glob(f'Fences/H{n}_*.lean'): os.remove(f)
for i in range(NC):
    open(f'Fences/H{n}_{i}.lean','w').write(f'''import Fences.Acc{n}

/-! Core interval {i} of {NC}, n = {n} (`native_decide`; build with LIB=1). -/

namespace Fences.Data{n}
theorem core_{i} : Fast.coreF B a1 (Fast.ordF B a1 {i}) {i} = true := by native_decide
end Fences.Data{n}
''')
impH=''.join(f'import Fences.H{n}_{i}\n' for i in range(NC))
steps=''.join(f'  have h{i+1} := h{i}.step (by norm_num) part_{i+1}\n' for i in range(N))
open(f'Fences/U{n}.lean','w').write(f'''import Fences.FastUpper
import Fences.C{n}
{impH}
/-! The upper bound for n = {n} from {N} parts of the fast pass. -/

namespace Fences.Data{n}
theorem upper {{F : Finset (Finset Cell)}} (hF : IsFence {n} F) {{R : Finset Cell}} (hR : IsRegion F R) : R.card < {area+1} := by
  have h0 := Fast.done_zero B {de} {n} {k0}
{steps}  exact Fast.upper_bound_fast (by norm_num) (by norm_num) (by norm_num) h{N} states fin (ord := Fast.ordF B a1) (fun i hi => by
    rw [core_len] at hi
    interval_cases i
    exacts [{', '.join(f'core_{i}' for i in range(NC))}]) hF hR
end Fences.Data{n}
''')
