#!/usr/bin/env python3
"""Test of the lemmas on one-cell holes and full cells on all animals with 7 <= n <= N cells (default 10): filling and emptying are inverse to each other,
the numbers of holes and full cells change as stated, the filled piece does not change. Then the construction of the lemma "many holes, many full cells" on random animals:
adding the 3x3 squares around cells at distance >= 3 gives an animal with the chosen holes, and new holes lie within distance 2."""
import sys, random
from common import need, finish
def fix(n):
    S={frozenset([(0,0)])}
    for _ in range(n-1):
        T=set()
        for P in S:
            for x,y in P:
                for c in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                    if c not in P:
                        Q=P|{c}; a=min(p[0] for p in Q);b=min(p[1] for p in Q)
                        T.add(frozenset((u-a,v-b) for u,v in Q))
        S=T
    return S
def nb(c): return [(c[0]+i,c[1]+j) for i in(-1,0,1) for j in(-1,0,1) if i or j]
def holes(P):
    w=max(p[0] for p in P);h=max(p[1] for p in P)
    return [(x,y) for x in range(w+1) for y in range(h+1) if (x,y) not in P and all(q in P for q in nb((x,y)))]
def full(P): return [c for c in P if all(q in P for q in nb(c))]
def conn(S):
    S=set(S); st=[S.pop()]
    while st:
        x,y=st.pop()
        for q in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if q in S: S.remove(q); st.append(q)
    return not S
def filled(P):
    a=min(x for x,y in P)-1;b=min(y for x,y in P)-1;c=max(x for x,y in P)+1;d=max(y for x,y in P)+1; out={(a,b)}; st=[(a,b)]
    while st:
        for q in nb(st.pop()):
            if a<=q[0]<=c and b<=q[1]<=d and q not in P and q not in out: out.add(q); st.append(q)
    return frozenset((x,y) for x in range(a,c+1) for y in range(b,d+1) if (x,y) not in out)
prev=None
for n in range(7,(int(sys.argv[1]) if len(sys.argv)>1 else 10)+1):
    An=fix(n); H=F=bad=0
    for P in An:
        h=holes(P); f=full(P); H+=len(h); F+=len(f)
        for x in h:
            Q=P|{x}; bad+=not(len(f)+1<=len(full(Q))<=len(f)+9) or len(holes(Q))!=len(h)-1 or filled(Q)!=filled(P)
        for x in f: bad+=x not in holes(P-{x}) or not conn(P-{x})
    need(bad==0 and prev in(None,F),f'n={n}: {len(An)} animals, {H} holes, {F} full cells = holes for n-1'); prev=H
random.seed(1); bad=0
for _ in range(300):
    P={(0,0)}; L=[(0,0)]; n=random.randint(30,150)
    while len(P)<n:
        x,y=random.choice(L); d=random.choice(((1,0),(-1,0),(0,1),(0,-1))); q=(x+d[0],y+d[1])
        if q not in P: P.add(q); L.append(q)
    Y=[]
    for p in sorted(P):
        if all(max(abs(p[0]-q[0]),abs(p[1]-q[1]))>=3 for q in Y): Y.append(p)
    X=random.sample(Y,random.randint(1,len(Y))); add={q for x in X for q in nb(x)}
    near=lambda y:any(max(abs(y[0]-x[0]),abs(y[1]-x[1]))<=2 for x in X)
    Q=frozenset((P|add)-set(X)); R=frozenset(P|add)
    hs=lambda P:{q for p in P for q in nb(p) if q not in P and all(r in P for r in nb(q))}
    bad+=not(25*len(Y)>=n and conn(Q) and set(X)<=hs(Q) and all(near(y) for y in hs(Q)-hs(P)) and n-len(X)<=len(Q)<=n+7*len(X)
             and set(X)<=set(full(R)) and all(near(y) for y in set(full(R))-set(full(P))) and n<=len(R)<=n+8*len(X))
need(bad==0,'construction with 3x3 squares on 300 random animals'); finish()
