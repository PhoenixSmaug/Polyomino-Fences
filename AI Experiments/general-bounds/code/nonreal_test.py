#!/usr/bin/env python3
"""Test of the asymptotic formulas in the proof that the two-point function of polyominoes has poles at nonreal energies (axial cylinder of width 7, momentum 0, 40 digits):
eigenvalue lambda = z^2 (1 + i sqrt(2z) + O(z)), W f = z^2 (1 + O(sqrt z)) for the eigenvector f normalised by f(d_2) = 1, amplitude of lambda^t in G(t) ~ (i/sqrt 2) z^(11/2)."""
from spec import *
import mpmath as mp
from common import need, finish
mp.mp.dps=40
def cells(s,L): return [(s>>(4*i))&15 for i in range(L)]
def setup(t):
    L=t.L; idx={int(s):i for i,s in enumerate(t.st)}; u0=np.zeros(t.n); e=np.zeros(t.n); occ=np.zeros((t.n,L))
    for i,s in enumerate(t.st):
        c=cells(int(s),L); occ[i]=[1 if v else 0 for v in c]; e[i]=1. if max(c)==1 else 0.
        # run partition of the ring
        o=[v>0 for v in c]
        if all(o): p=[1]*L
        else:
            p=[0]*L; b=o.index(False); lab=0
            for r in range(1,L+1):
                a=(b+r)%L
                if o[a]:
                    if not o[(a-1)%L]: lab+=1
                    p[a]=lab
            d={}; p=[0 if v==0 else d.setdefault(v,len(d)+1) for v in p]
        if p==c: u0[i]=t.w[1]**sum(o)
    return u0,e,occ
def orbits(t):
    rep=-np.ones(t.n,int); L=t.L; o=[]
    for i in range(t.n):
        if rep[i]<0:
            m=[i]; j=t.rot[i]
            while j!=i: m.append(j); j=t.rot[j]
            for q in m: rep[q]=len(o)
            o.append(m)
    return rep,o
L=7; t=T(0,0,L); rep,o=orbits(t); n=len(o); S=[cells(int(t.st[m[0]]),L) for m in o]; sz=[sum(1 for v in c if v) for c in S]
t.w=np.array([1.,1.,0,0,0]); N=np.zeros((n,n))          # N[a,b]: number of rows leading from a representative of b to the orbit a
for b in range(n):
    e=np.zeros(t.n); e[o[b][0]]=1; np.add.at(N[:,b],rep,t.mul(e))
t.weights(1.); u0,e1,_=setup(t); u0=[u0[m].sum() for m in o]; fin=[e1[m[0]] for m in o]
d2=[i for i in range(n) if sz[i]==2 and max(S[i])==2 and any(S[i][j] and S[i][(j+2)%L] for j in range(L))][0]
for zs in ('1e-3','1e-5'):
    z=mp.mpf(zs); q=mp.sqrt(z); M=mp.matrix(n,n)
    for a in range(n):
        for b in np.nonzero(N[a])[0]: M[a,int(b)]=int(round(N[a,b]))*z**sz[a]
    I=mp.eye(n); u=mp.lu_solve(I-M,mp.matrix([mp.mpf(float(u0[a]))*z**sz[a] for a in range(n)])); w=mp.lu_solve((I-M).T,mp.matrix([mp.mpf(float(x)) for x in fin]))
    lam=z**2*(1+1j*mp.sqrt(2*z)+1.5*z); r=mp.matrix([mp.mpc(1+i%5,.3) for i in range(n)]); l=r.copy()
    for _ in range(6):
        A=M-lam*I*(1+mp.mpf(10)**-22); r=mp.lu_solve(A,r); l=mp.lu_solve(A.T,l); r/=mp.norm(r); l/=mp.norm(l); lam=(l.T*(M*r))[0]/(l.T*r)[0]
    r/=r[d2]; Wf=sum(w[i]*sz[i]*r[i] for i in range(n)); amp=Wf*sum(l[i]*sz[i]*u[i] for i in range(n))/(l.T*r)[0]/L
    x=lam/z**2; c=amp/z**mp.mpf(5.5)*mp.sqrt(2)/1j
    print(f'z={zs}: lambda/z^2 = {mp.nstr(x,8)}, W f/z^2 = {mp.nstr(Wf/z**2,8)}, amplitude/(i z^5.5/sqrt 2) = {mp.nstr(c,6)}')
    need(abs(x-1-1j*mp.sqrt(2*z))<3*z and abs(Wf/z**2-1)<20*q and abs(c-1)<20*q,f'the three formulas at z={zs}')
finish()
