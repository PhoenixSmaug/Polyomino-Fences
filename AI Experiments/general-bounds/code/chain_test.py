#!/usr/bin/env python3
"""Test of the construction in the proof of Theorem "every direction occurs": random animals of equal width are glued to a chain with a right angle.
Checked: number of cells, connected, the parts can be recovered, all cells within 6w of the line L."""
import random, math
from common import need, finish
random.seed(1)
def grow(m):
    P=[(0,0)];S={(0,0)}
    while len(P)<m:
        x,y=random.choice(P);d=random.choice(((1,0),(-1,0),(0,1),(0,-1)));q=(x+d[0],y+d[1])
        if q not in S:S.add(q);P.append(q)
    return norm(P)
def norm(P):
    a=min(x for x,y in P);b=min(y for x,y in P);return frozenset((x-a,y-b) for x,y in P)
def dims(P):return max(x for x,y in P)-min(x for x,y in P)+1,max(y for x,y in P)-min(y for x,y in P)+1
def conn(S):
    S=set(S);st=[S.pop()]
    while st:
        x,y=st.pop()
        for q in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if q in S:S.remove(q);st.append(q)
    return not S
ry=lambda c:(c[0],-c[1]);rx=lambda c:(-c[0],c[1]);tr=lambda c:(c[1],c[0]);idt=lambda c:c
def build(Qs,k1,w):
    placed=[];cur=None
    for i in range(k1):
        Q=Qs[i];b=min(c for c in Q if c[0]==0);t=max(c for c in Q if c[0]==w-1);h=dims(Q)[1]
        if i<k1-1:
            y=0 if cur is None else cur[1];f=idt if (t[1]-b[1]<=0)==(y>=0) or t[1]==b[1] else ry
        else:f=idt if 2*(h-1-t[1])<=h-1 else ry
        e=f(b);z=(0,0) if cur is None else (cur[0]+1,cur[1]);s=(z[0]-e[0],z[1]-e[1])
        placed.append({(f(c)[0]+s[0],f(c)[1]+s[1]) for c in Q});g=f(t);cur=(g[0]+s[0],g[1]+s[1])
    u1=None
    for j in range(len(Qs)-k1):
        U={tr(c) for c in Qs[k1+j]};top=max(c for c in U if c[1]==w-1)
        if j==0:
            b=min(c for c in U if c[0]==0);f=idt if 2*(w-1-b[1])>=w-1 else ry;z=(cur[0]+1,cur[1])
        else:
            b=min(c for c in U if c[1]==0);dx=top[0]-b[0];xi=cur[0]-u1;f=idt if (dx>=0)==(xi<w) or dx==0 else rx;z=(cur[0],cur[1]+1)
        e=f(b);s=(z[0]-e[0],z[1]-e[1]);R={(f(c)[0]+s[0],f(c)[1]+s[1]) for c in U};placed.append(R)
        T=max(y for x,y in R);g=f(top) if f is not ry else f(max(c for c in U if c[1]==0));cur=(g[0]+s[0],g[1]+s[1]);assert cur in R and cur[1]==T
        if j==0:u1=cur[0]
    return placed
def decode(Z,k1,k2,w):
    out=[];x0=min(x for x,y in Z);Z=set(Z)
    for i in range(k1-1):
        R={c for c in Z if x0+i*w<=c[0]<x0+(i+1)*w};out.append(R);Z-=R
    up=[]
    for j in range(k2-1):
        T=max(y for x,y in Z);R={c for c in Z if c[1]>T-w};up.append(R);Z-=R
    R={c for c in Z if c[0]<x0+k1*w};out.append(R);Z-=R
    if k2:out.append(Z)
    return out+up[::-1]
cnt=0;worst=0
for m in (4,7,12,25,60):
    pool={}
    for _ in range(4000):
        Q=grow(m);w,h=dims(Q)
        if w>=h:pool.setdefault(w,[]).append(Q)
    for w,L in pool.items():
        for _ in range(60):
            k1=random.randint(1,7);k2=random.randint(0,k1);Qs=[random.choice(L) for _ in range(k1+k2)];pl=build(Qs,k1,w)
            Z=set().union(*pl);assert len(Z)==m*(k1+k2) and conn(Z)
            assert decode(Z,k1,k2,w)==pl
            for x,y in Z:
                d=min(math.hypot(x-min(max(x,0),k1*w),y),math.hypot(x-k1*w,y-min(max(y,0),k2*w)));worst=max(worst,d/w)
            cnt+=1
need(cnt > 1000 and worst <= 6, "%d chains: disjoint, connected, decoded correctly; largest distance from L: %.2f w" % (cnt, worst)); finish()
