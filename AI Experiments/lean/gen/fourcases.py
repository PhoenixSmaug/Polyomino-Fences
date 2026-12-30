#!/usr/bin/env python3
"""writes Fences/FourData.lean (the three multisets with multipliers) and Fences/FourCases.lean (the theorems). Input: ../higher-n/results/d{n}_{T}.{i}.cert"""
import os
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); H=R+"/../higher-n/results/"
cases=[("21",21,959361321970614636251,1),("17a",17,14627764259598026,4),("17b",17,14627764259598026,6)]
def wrap(items,w=150):
    out=[];l=""
    for x in items:
        if len(l)+len(x)+2>w: out.append(l); l=""
        l+=x+", "
    out.append(l); return "\n  ".join(o.rstrip() for o in out).rstrip(",")
D="import Fences.ComputeFour\n\n/-!\n# The three multisets that the one-arc bound does not exclude (written by gen/fourcases.py; doubled classes `⟨a, c, multiplicity⟩`, `d = 8 ΣΔ`)\n-/\n\nnamespace Fences.FourData\n\n"
C="import Fences.FourArc\nimport Fences.FourData\n\n/-!\n# The three exact searches (`native_decide`; build with LIB=1, see mklib.sh)\n\nEach theorem says: no closed sequence of vectors with these classes and multiplicities reaches the target,\n`8 area2 + 8 d < 64 T` (`area2` = twice the area in doubled coordinates = 8 times the area).\n-/\n\nnamespace Fences\nopen FourData\n\n"
for s,n,T,i in cases:
    L=open(f"{H}d{n}_{T}.{i}.cert").read().split("\n")
    v=[int(x) for x in L[0].split()[1:]]; lam=L[1].split()[1:]; assert L[0][0]=="M" and L[1][0]=="L"
    cl=[f"⟨{a}, {c}, {m}⟩" for a,c,m in zip(v[1::3],v[2::3],v[3::3])]
    D+=f"/-- n = {n} -/\ndef M{s} : List Cls := [\n  {wrap(cl)}]\ndef d{s} : Int := {v[0]}\ndef T{s} : Nat := {T}\ndef lam{s} : List Int := [\n  {wrap(lam)}]\n\n"
    C+=f"theorem excl4_{s} : excl4 M{s} d{s} T{s} lam{s} = true := by native_decide\n\n/-- n = {n}, target {T} -/\ntheorem case_{s} {{vs : List Vec}} (h0 : vs.sum = 0) (hM : HasClasses vs M{s}) :\n    8 * area2 vs + 8 * ({v[0]}) < 64 * {T} := by\n  have := excl4_sound excl4_{s} h0 hM\n  simpa only [d{s}, T{s}, Nat.cast_ofNat] using this\n\n"
open(R+"/Fences/FourData.lean","w").write(D+"end Fences.FourData\n"); open(R+"/Fences/FourCases.lean","w").write(C+"end Fences\n")
