#!/usr/bin/env python3
"""Two independent computations of C_z(p)/C_z(0) at complex p: the series with Pade approximants (series.py) and the resolvent of the transfer matrix on an axial cylinder of width 13.
z = 0.2, p.p = zeta with three complex values, real k = 2 pi j/13. Required: agreement to 0.5 percent (absolute error 0.005 where the value is below 1); the finite width alone changes C_z(0) by 0.3 percent."""
import os
from series import *
from spec import T
from common import need, finish
def solve(t,b,tr):
    x=b.copy();y=b.copy()
    for _ in range(4000):
        y=t.mul(y,tr); x+=y
        if abs(y).max()<1e-16*abs(x).max(): break
    return x
def boundary(t):
    L=t.L; st=t.st; C=np.array([(st>>np.uint64(4*i))&np.uint64(15) for i in range(L)]).T.astype(int); occ=(C>0); e=(C.max(1)==1).astype(float)
    if t.kind: ok=(np.sort(C,1)[:,1:]==np.sort(C,1)[:,:-1])&(np.sort(C,1)[:,1:]>0); run=~ok.any(1)
    else:
        nb=np.roll(occ,-1,1); same=(C==np.roll(C,-1,1)); run=np.ones(t.n,bool)
        # number of blocks = number of runs on the ring
        r=(occ&~np.roll(occ,1,1)).sum(1); r[occ.all(1)]=1; run=C.max(1)==r
    u0=np.where(run,t.w[1]**occ.sum(1),0.); return u0,e,occ.astype(float)
def arnoldi(t,b,m):
    n=len(b); V=np.zeros((m+1,n),complex if np.iscomplexobj(b) else float); H=np.zeros((m+1,m),V.dtype); be=np.linalg.norm(b); V[0]=b/be
    for j in range(m):
        w=t.mul(V[j])
        for _ in range(2):
            h=V[:j+1].conj()@w; w=w-h@V[:j+1]; H[:j+1,j]+=h
        H[j+1,j]=np.linalg.norm(w)
        if H[j+1,j]<1e-13: return V[:j+1],H[:j+1,:j+1],be
        V[j+1]=w/H[j+1,j]
    return V[:m],H[:m,:m],be
class CC:
    def __init__(s,t,js,m=60):
        s.t=t; L=t.L; u0,e,occ=boundary(t); u=solve(t,u0,False); w=solve(t,e,True); s.d={}
        for j in js:
            q=2*np.pi*j/L; ph=np.exp(1j*q*np.arange(L)); b=(occ@ph)*u; f=(occ@ph.conj())*w
            if j==0: b=b.real;f=f.real
            V,H,be=arnoldi(t,b,m); s.d[j]=(V@f*be/L,H,np.exp(-1j*q/2) if t.kind else 1.,(f@b)/L)
        s.chi=s(0,0)
    def k(s,j): return 2*np.pi*j/s.t.circ
    def __call__(s,om,j,mm=None):
        g,H,ph,G0=s.d[j]; mm=mm or len(H); a=s.t.a; r=-G0
        for sg in(1,-1):
            z=np.exp(sg*1j*om*a)*ph; e=np.zeros(mm,complex); e[0]=1; r=r+g[:mm]@np.linalg.solve(np.eye(mm)-z*H[:mm,:mm],e)
        return r
z=.2; t=T(0,0,13).weights(z); c=CC(t,range(0,4),60); S=Ser(os.path.join(os.path.dirname(os.path.abspath(__file__)),'data/pairs21.txt'))
chi=complex(val(S,0,0,mp.mpf(z))[0]); need(abs(chi/c.chi-1)<5e-3,f'chi: series {chi.real:.4f}, cylinder {c.chi.real:.4f}')
for ze in (0.54,0.54j,0.54*np.exp(1j*np.pi*.75)):
    for j in (1,2,3):
        k=c.k(j); om=complex(np.sqrt(ze-k*k+0j)); v=complex(val(S,k,om,mp.mpf(z))[0]/c.chi); u=complex(c(om,j)/c.chi)
        need(abs(u-v)<5e-3*max(1,abs(u)),f'zeta {complex(ze):.3f} k {k:.3f}: series {v:.5f} cylinder {u:.5f}')
finish()
