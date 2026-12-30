#!/usr/bin/env python3
"""Ising model on Z^2 above the critical temperature: the anisotropy c1 at |p| = 1/xi, from 4 c1 = D(q,0) - D(q,45 degrees) with the axial and the diagonal transfer matrix at momentum 0.
ising_test.py [b1,b2,..], default 0.2,0.25,0.3. Checks c1 xi^2 = 2.65, 2.63, 2.62 (times 1e-3) for these values."""
import numpy as np, sys
def layer_ax(L,b):
    s=np.arange(2**L); r=((s<<1)|(s>>(L-1)))&(2**L-1); d=np.array([bin(x).count('1') for x in s^r]); h=np.exp(b*(L-2*d)/2); return h
def mk(L,b,kind):
    n=2**L; W=np.array([[np.exp(b),np.exp(-b)],[np.exp(-b),np.exp(b)]])
    if kind==0:
        h=layer_ax(L,b)
        def f(x,tr=False):
            x=(x*h).reshape([2]*L)
            for i in range(L): x=np.moveaxis(np.tensordot(W,x,axes=(1,i)),0,i)
            return x.reshape(-1)*h
    else:
        E=np.exp(b*np.array([[[ (1-2*a)*((1-2*c)+(1-2*d)) for d in(0,1)] for c in(0,1)] for a in(0,1)])) # E[new,old_i,old_i+1]
        def f(x,tr=False):
            if tr: # reflected direction: new_i touches old_i, old_{i-1}: transpose = conjugation by reversal
                return f(x.reshape([2]*L).transpose(range(L-1,-1,-1)).reshape(-1)).reshape([2]*L).transpose(range(L-1,-1,-1)).reshape(-1)
            y=np.zeros((2,)*(L+1)); x=x.reshape([2]*L)
            for a in(0,1): y[(a,)+(a,)+(slice(None),)*(L-1)]=x[a]   # axis0: copy of old_0
            for i in range(L):
                y=np.moveaxis(y,1+i,1)
                if i<L-1:
                    y=np.moveaxis(y,1+i+1,2); y=np.einsum('acd,xcd...->xad...',E,y); y=np.moveaxis(y,2,1+i+1); y=np.moveaxis(y,1,1+i)
                else:
                    y=np.einsum('acd,dc...->a...',E,y); y=np.moveaxis(y,0,i)
            return y.reshape(-1)
    return f
def run(L,b,kind,qs,m=40):
    f=mk(L,b,kind); r=np.ones(2**L)
    for _ in range(400):
        r2=f(r); lam=np.linalg.norm(r2); r2/=lam; e=abs(r2-r).max(); r=r2
        if e<1e-14: break
    l=np.ones(2**L)
    for _ in range(400):
        l2=f(l,True); l2/=np.linalg.norm(l2); e=abs(l2-l).max(); l=l2
        if e<1e-14: break
    M=np.array([L-2*bin(s).count('1') for s in range(2**L)],float); v=M*r; g=M*l/(l@r); V=[v/np.linalg.norm(v)]; be=np.linalg.norm(v); H=np.zeros((m+1,m))
    for j in range(m):
        w=f(V[j])/lam
        for _ in range(2):
            for i in range(j+1): h=V[i]@w; H[i,j]+=h; w=w-h*V[i]
        H[j+1,j]=np.linalg.norm(w)
        if H[j+1,j]<1e-11: m=j+1; break
        V.append(w/H[j+1,j])
    H=H[:m,:m]; gv=np.array([g@V[i] for i in range(m)])*be; a=2**-.5 if kind else 1.
    def C(om):
        z=np.exp(1j*om*a); e=np.zeros(m); e[0]=1; return (2*(gv@np.linalg.solve(np.eye(m)-z*H,e)).real-g@v)/L
    c0=C(0); xi=np.sqrt(c0/C(.02)-1)/.02; return xi,[C(q) for q in qs],c0,C
from common import need, finish
want={.2:2.653e-3,.25:2.631e-3,.3:2.620e-3}
for b in [float(x) for x in (sys.argv[1] if len(sys.argv)>1 else '0.2,0.25,0.3').split(',')]:
    out=[]
    for La,Ld in((10,8),(12,9),(14,10)):
        xi,_,c0,C=run(La,b,0,[]); xd,_,d0,D=run(Ld,b,1,[]); q=1/xi; out.append((xi,xd,(C(q)/c0-D(q)/d0)/4))
    print('beta',b,' '.join('L=%d/%d xi %.4f %.4f c1 %.4e c1*xi^2 %.4e |'%(p+(o[0],o[1],o[2],o[2]*o[0]**2)) for p,o in zip(((10,8),(12,9),(14,10)),out)),flush=True)
    o=out[-1]
    if b in want: need(abs(o[2]*o[0]**2-want[b])<2e-6,f'c1 xi^2 at beta={b}')
finish()
