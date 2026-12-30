#!/usr/bin/env python3
"""C_z(p) = sum_x G_z(x) exp(-ip.x) for complex p, from the exact numbers of pairs of cells (pairs.cpp, data/pairs21.txt), continued in z by Pade approximants. Used by boost_table.py and cylinder_test.py."""
import sys, numpy as np, mpmath as mp
mp.mp.dps=50
def load(fn):
    H={}
    for l in open(fn):
        a=l.split()
        if a[0]=='n': n=int(a[1]); H[n]=(int(a[2]),[])
        else: H[n][1].append(tuple(map(int,a)))
    N=max(H); D=sorted({(x,y) for n in H for x,y,c in H[n][1]}); ix={d:i for i,d in enumerate(D)}
    M=[[0]*len(D) for _ in range(N+1)]
    for n in H:
        for x,y,c in H[n][1]: M[n][ix[x,y]]=2*c
    return N,D,M,[0]+[n*H[n][0] for n in range(1,N+1)]
class Ser:
    def __init__(s,fn): s.N,s.D,s.M,s.d0=load(fn); s.chi=[0]+[s.d0[n]+sum(s.M[n]) for n in range(1,s.N+1)]
    def coef(s,p1,p2):
        ex=[mp.exp(1j*p1*k) for k in range(-s.N,s.N+1)]; ey=[mp.exp(1j*p2*k) for k in range(-s.N,s.N+1)]; o=s.N
        w=[(ex[x+o]*ey[y+o]+ex[-x+o]*ey[-y+o])/2 for x,y in s.D]
        return [mp.mpf(0)]+[s.d0[n]+mp.fsum(c*t for c,t in zip(s.M[n],w) if c) for n in range(1,s.N+1)]
def pade(c,z,L,M):
    """[L/M] at z, coefficients c[0..]"""
    A=mp.matrix(M,M); b=mp.matrix(M,1); g=lambda i:c[i] if i>=0 else mp.mpf(0)
    for i in range(M):
        for j in range(M): A[i,j]=g(L+i-j)
        b[i]=-g(L+i+1)
    q=[mp.mpf(1)]+list(mp.lu_solve(A,b)); p=[mp.fsum(q[j]*g(i-j) for j in range(min(i,M)+1)) for i in range(L+1)]
    return mp.polyval(p[::-1],z)/mp.polyval(q[::-1],z)
ZC=1/mp.mpf('4.0625696')
def bias(c,g=2):
    f=[mp.binomial(g,i)*(-1/ZC)**i for i in range(len(c))]; return [mp.fsum(f[j]*c[i-j] for j in range(i+1)) for i in range(len(c))]
def val(S,p1,p2,z,g=2):
    c=bias(S.coef(p1,p2)[1:],g); n=len(c)-1; v=[pade(c,z,a,n-a) for a in(n//2-1,n//2,n//2+1)]+[pade(c[:-1],z,(n-1)//2,n-1-(n-1)//2),pade(c[:-2],z,(n-2)//2,n-2-(n-2)//2)]
    v=sorted(v,key=lambda t:abs(t)); m=v[2]; e=sorted(abs(t-m) for t in v)[3]
    F=z/(1-z/ZC)**g; return F*m,abs(F)*e
