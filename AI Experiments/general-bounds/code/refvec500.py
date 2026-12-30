#!/usr/bin/env python3
"""Directions of the longest vectors of random 500-ominoes: evaluation of the published samples (13 384 863 vectors, 310 files).
A tie of k vectors has the weights 1/k.  Errors: jackknife over the files.
Usage: refvec500.py ARCHIVE     ARCHIVE = data/refvec-500-13500K-samples.tgz in the folder "Second Paper/Larger-Fences" of the companion
repository of the paper Optimal Polyomino Fences (32 MB, not included here).  About 1 minute."""
import io, sys, tarfile
import numpy as np
if len(sys.argv) != 2: sys.exit(__doc__)
f = sys.argv[1]
S=[];H={}
with tarfile.open(f) as t:
    for m in t:
        if not m.name.endswith(".csv"):continue
        d=np.loadtxt(io.StringIO(t.extractfile(m).read().decode()),delimiter=",",skiprows=1,ndmin=2);x,y,k=d[:,1],d[:,2],d[:,3];w=1/k;assert (d[:,0]==500).all() and (x>=y).all() and (y>=0).all()
        l=np.hypot(x,y);a=np.arctan2(y,x);r=[w.sum(),(w*l).sum()]+[(w*l*np.cos(4*j*a)).sum() for j in range(1,41)]
        r+=list(np.histogram(a,bins=np.linspace(0,np.pi/4,10),weights=w*l)[0]);r+=[(w*(x+y)).sum(),(w*x).sum()];S.append(r)
        u,c=np.unique(np.c_[x,y],axis=0,return_inverse=True);z=np.bincount(c.ravel(),w)
        for p,q in zip(map(tuple,u.astype(int)),z):H[p]=H.get(p,0)+q
S=np.array(S);T=S.sum(0);n=len(S);J=T-S
def est(g):
    v=g(T);j=np.array([g(z) for z in J]);return v,np.sqrt((n-1)/n*((j-j.mean(0))**2).sum(0))
print("files",n,"samples",T[0],"diagonal vectors",sum(q for (a,b),q in H.items() if a==b))
mu=est(lambda t:t[1]/t[0]);print("mu %.4f +- %.4f"%mu)
c=est(lambda t:t[2:42]/t[1]);print("c4,c8,...,c32",np.round(c[0][:8],5),"+-",np.round(c[1][:8],5));print("times mu",np.round(c[0][:8]*mu[0],3),"+-",np.round(c[1][:8]*mu[0],3))
b=est(lambda t:9*t[42:51]/t[1]);print("bins of 5 deg",np.round(b[0],4),"+-",np.round(b[1],4))
print("4 pi F/(mu A)^2 (Fourier, 40 terms) %.7f +- %.7f"%est(lambda t:1-2*sum((t[1+j]/t[1])**2/(16*j*j-1) for j in range(1,41))))
v=np.array(list(H.keys()),float);w=np.array(list(H.values()));s=v[:,1]/v[:,0];o=np.argsort(s,kind="stable");a,cc,w=v[o,0],v[o,1],w[o];ca=np.r_[0,np.cumsum(a*w)];cy=np.r_[0,np.cumsum(cc*w)]
F=sum(w[i]*(a[i]*ca[-1]+cc[i]*ca[i]+a[i]*(cy[-1]-cy[i])) for i in range(len(w)))/16;print("4 pi F/(mu A)^2 (direct)",4*np.pi*F/T[1]**2)
