#!/usr/bin/env python3
"""Lowest energies on cylinders. levels.py KIND L1 L2 z1,z2,.. j1,j2,.. [MODEL K]: KIND 0 axial, 1 diagonal; widths L1..L2; momenta 2 pi j/C; MODEL 0 polyominoes, 1 bond percolation; K levels.
data/levels-ax.txt = levels.py 0 12 15 0.05,0.1,0.15,0.2,0.22,0.23,0.24,0.24614962904266305 0,1,2,3 0 10, data/levels-di.txt the same with 1 8 11 (some minutes).
levels.py table: recomputes the entries of the table "first complex level" (E_2/m and kC) from these two files."""
import sys,time,os,re
import numpy as np
if sys.argv[1]=='table':
    here=os.path.dirname(os.path.abspath(__file__))
    for f,want in(('ax',{(z,L) for z in(.1,.2) for L in(12,15)}|{(z,L) for z in(.22,.24) for L in(12,14)}),('di',{(z,L) for z in(.1,.2,.22,.24) for L in(8,11)})):
        R={}
        for l in open(f'{here}/data/levels-{f}.txt'):
            m=re.match(r'model \d kind (\d) L (\d+) C ([\d.]+) n \d+ z ([\d.]+) Q \S+ mom (\d+): (.*?)  \[',l); ev=[]
            for w in m[6].split(): a=re.match(r'(-?[\d.]+)(?:\+([\d.]+)i)?$',w); ev.append(complex(float(a[1]),float(a[2] or 0)))
            R[int(m[2]),float(m[4]),int(m[5])]=(float(m[3]),ev)
        a=2**.5 if f=='di' else 1; top=np.pi*a
        for z,L in sorted(want):
            C=R[L,z,0][0]; mass=R[L,z,0][1][0].real; js=[j for j in range(4) if (L,z,j) in R]
            # dispersion relation of the lowest level: cosine interpolation in the momenta j=0..3
            ks=np.array([2*np.pi*j/C for j in js]); eps=np.array([min(R[L,z,j][1],key=lambda e:e.real).real for j in js])
            co=np.linalg.solve(np.array([[np.cos(n*k*a) for n in range(len(js))] for k in ks]),eps)
            F=lambda k:sum(c*np.cos(n*k*a) for n,c in enumerate(co)); D=lambda k:sum(-n*a*c*np.sin(n*k*a) for n,c in enumerate(co))
            e=min((x for x in R[L,z,0][1][1:] if x.imag>0 and abs(x.imag-top)>1e-3),key=lambda x:x.real); k=complex(4,2)/C
            for _ in range(60): k-=(2*F(k)-e)/(2*D(k))
            print(f'z {z:<5} {f} width {L:2d}  mC {mass*C:6.2f}  E2/m {e.real/mass:.3f}+-{e.imag/mass:.3f}i  kC {k.real*C:.2f}+-{abs(k.imag)*C:.2f}i')
    sys.exit()
from spec import T,fmt
kind,L1,L2=map(int,sys.argv[1:4]); zs=[float(x) for x in sys.argv[4].split(',')]; js=[int(x) for x in sys.argv[5].split(',')]
model=int(sys.argv[6]) if len(sys.argv)>6 else 0; k=int(sys.argv[7]) if len(sys.argv)>7 else 8
for L in range(L1,L2+1):
    t0=time.time(); t=T(model,kind,L,6000000)
    for z in zs:
        t.weights(z)
        for j in js: print(f'model {model} kind {kind} L {L} C {t.circ:.4f} n {t.n} z {z} Q 1.0 mom {j}: '+' '.join(fmt(x) for x in t.E(t.eig(j,k=k)))+f'  [{time.time()-t0:.0f}s]',flush=True)
