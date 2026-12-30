#!/usr/bin/env python3
"""genbig.py n: (untrusted) data for upperBig; break points like multisets.cpp. Core intervals are bisected as in the C++ run; write Fences/Data{n}.lean"""
import sys,math,os
HERE=os.path.dirname(os.path.abspath(__file__)); UB=os.path.join(HERE,'../../upper-bound/')
OPT={5:128,6:1597,7:19733,8:279378,9:4010382,10:60946897,11:935299524,12:14634455888,13:229946898210,14:3637981626331,15:57696722580881,16:917858093797379,17:14627764259598025}
WB={6:(60,60),7:(400,400),8:(3000,3000),9:(3000,3000),10:(3000,3000),11:(2500,2500),12:(1000,300),13:(1000,300),14:(60000,20000),15:(300000,100000),16:(3000,1000),17:(1200000,400000)}
PC={6:35,7:108,8:369,9:1285,10:4655,11:17073,12:63600,13:238591,14:901971,15:3426576,16:13079255,17:50107909}
def phi(a,c,b,e): return max(a*(b+e),(a+c)*b)
n=int(sys.argv[1]); T=OPT[n]+1; MU=19
if n>=16: UB=os.path.join(HERE,"../../large-n/")
ref=[int(t) for t in open(UB+f'reference/n{n}.txt').read().split()[1:]]; L=[tuple(ref[i:i+3]) for i in range(0,len(ref),3)]; SC=next((m for a,c,m in L if a==0),1); L=[z for z in L if z[0]]  # '0 0 s': scaled by s, G is close to H/s
H=sum(m*k*phi(a,c,b,e) for a,c,m in L for b,e,k in L); W,B=WB[n]
w=math.isqrt(64*H*W); s=w; C=H//SC; low=[C-w]; high=[C+w]
while s<C: s=2*s if n<15 or n>=17 else 27*s//10; low.insert(0,max(0,C-s)); high.append(min(2*C,C+s))
core=[C-w,C+w]
f=os.path.join(HERE,f'core{n}.txt')
if (n<=12 or n>=17) and os.path.exists(f): core=[int(x) for x in open(f).read().split()]
cl=lambda t:'['+', '.join('⟨%d, %d, %d⟩'%x for x in t)+']'
cert=[]; ls=open(UB+f'certificates/n{n}.txt').read().splitlines()
for i in range(0,len(ls)-1,2):
    m=[int(t) for t in ls[i].split()[2:]]; lam=ls[i+1].split()[1:]
    if any(x!='0' for x in lam): cert.append((sorted(tuple(m[j:j+3]) for j in range(0,len(m),3)),lam))
out=f'''import Fences.ComputeBig

/-! Data for the check of the upper bound for n = {n}, written by gen/genbig.py. Nothing in this file has to be trusted. -/

namespace Fences.Data{n}

def P : Par := ⟨{cl(L)}, {H}, {MU}, {PC[n].bit_length()+1}, {T}⟩
def B : BigData where
  P := P
  A := {2*n+2}
  R := {os.environ.get('RR','40' if n<=12 else '24')}
  low := {low}
  core := {core}
  high := {high}
  drop := {B*64*H}
  cert := [{', '.join('('+cl(m)+', ['+', '.join(l)+'])' for m,l in cert)}]

end Fences.Data{n}
'''
g=os.path.join(HERE,f'../Fences/Data{n}.lean')
if not os.path.exists(g) or open(g).read()!=out: open(g,'w').write(out)
os.makedirs(os.path.join(HERE,'../tmp'),exist_ok=True)
out_=[a+b for br in (low,high) for a,b in zip(br,br[1:])]
open(os.path.join(HERE,f'../tmp/par{n}.txt'),'w').write(' '.join(map(str,[len(L)]+[x for t in L for x in t]+[H,MU,2*core[0],2*core[-1],B*64*H,len(out_)]+out_))+'\n')
