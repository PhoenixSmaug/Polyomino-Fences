#!/usr/bin/env python3
"""relax.py out_reference table [table ...]   heuristic: best multiset of the table for F + sum Delta - mu(sum D - 4) by exchanging groups of equal
pieces until nothing improves. Writes a reference line 'd a c m ...' (d = 8 sum Delta). Not part of the proof: any reference is valid."""
import sys, collections
def phi(a,c,x,y): return max(a*(x+y),(a+c)*x)
def read(files):
    T=collections.Counter(); base=0
    for name in files:
        for l in open(name):
            w=l.split()
            if w[0]=="TABLE": n,mu8,base=int(w[1]),int(w[5]),base+int(w[8])
            elif w[0]=="T":
                v=list(map(int,w[3:])); T[tuple(tuple(v[i:i+5]) for i in range(0,len(v),5))]+=int(w[1])
    return n,mu8,base,list(T.items())
def main():
    n,mu8,base,types=read(sys.argv[2:])
    classes=sorted({o[:2] for t,_ in types for o in t})
    ph={u:{v:phi(*u,*v) for v in classes} for u in classes}
    # start: weights of the table
    W={}
    for l in open(sys.argv[2]):
        w=l.split()
        if w[0]=="W": W[int(w[1]),int(w[2])]=int(w[3])
    use=[];cnt=collections.Counter()
    val=lambda o:o[4]-mu8*o[2]
    for t,m in types:
        j=max(range(len(t)),key=lambda j:W[t[j][:2]]+val(t[j])); x=[0]*len(t); x[j]=m; use.append(x); cnt[t[j][:2]]+=m
    g={u:sum(m*ph[u][v] for v,m in cnt.items()) for u in classes}
    # pairs of classes that occur together in several types: for fixed counts give each class to the types that gain most (sorted by difference of d)
    pairs=collections.defaultdict(list)
    for i,(t,m) in enumerate(types):
        for a in range(len(t)):
            for b in range(len(t)):
                if t[a][:2]<t[b][:2] and t[a][2]==t[b][2]: pairs[t[a][:2],t[b][:2]].append((val(t[b])-val(t[a]),i,a,b))
    pairs=[sorted(p,reverse=True) for p in pairs.values() if len(p)>1]
    def swap():
        c=False
        for p in pairs:
            tot=sum(use[i][b] for _,i,a,b in p); new=[]
            for df,i,a,b in p:
                m=use[i][a]+use[i][b]; q=min(m,tot); tot-=q; new.append(q)
            if sum(df*q for (df,*_),q in zip(p,new))>sum(df*use[i][b] for df,i,a,b in p):
                for (df,i,a,b),q in zip(p,new): m=use[i][a]+use[i][b]; use[i][b]=q; use[i][a]=m-q
                c=True
        return c
    rounds=0; ch=True
    while ch and rounds<3000:
        ch=swap(); rounds+=1
        for (t,m),x in zip(types,use):
            k=len(t)
            if k==1: continue
            for i in range(k):
                if not x[i]: continue
                for j in range(k):
                    if i==j or not x[i]: continue
                    u,v=t[i][:2],t[j][:2]
                    lin=2*(g[v]-g[u])+8*(val(t[j])-val(t[i])); sq=ph[u][u]+ph[v][v]-2*ph[u][v]
                    if lin+sq<=0: continue
                    s=x[i] if sq>=0 else min(x[i],max(1,(lin-sq)//(-2*sq)))
                    x[i]-=s; x[j]+=s; ch=True
                    if u!=v:
                        cnt[u]-=s; cnt[v]+=s
                        for q in classes: g[q]+=s*(ph[q][v]-ph[q][u])
    F64=sum(m*g[u] for u,m in cnt.items()); d=base; D=B=0
    for (t,m),x in zip(types,use):
        for o,k in zip(t,x): d+=k*o[4]; D+=k*o[2]; B+=k*o[3]
    print(f"n={n}: {len(types)} types, {rounds} rounds, F+Delta = {(F64+8*d)//64} + {(F64+8*d)%64}/64, sum D = {D}, parity {B%2}")
    # fine tuning: reference L = s*M + sum t (v-u) over nearly tied pairs of classes, chosen such that the linear bound at G = C = H/s becomes smallest
    s=4096; L=collections.Counter({u:s*m for u,m in cnt.items()}); red=[]
    def weights(): return {u:sum(m*ph[u][v] for v,m in L.items()) for u in classes}
    def bound(gg,H):                                                     # in cells (float for the comparison only), least over mu
        lam=2*H//s
        def at(mu64):
            tot=0; sD=0
            for t,m in types:
                z,D=max((lam*gg[o[:2]]+H*(8*o[4]-mu64*o[2]),o[2]) for o in t); tot+=m*z; sD+=m*D
            return tot+4*H*mu64+8*H*base-lam*lam//4,sD
        lo,hi=-2000,4000
        while hi-lo>1:
            k=(lo+hi)//2
            if at(k)[1]<=4: hi=k
            else: lo=k
        return at(hi)[0]*1000//(64*H)
    gg=weights(); H=sum(m*gg[u] for u,m in L.items())
    tied=set()
    for t,m in types:
        z=sorted(((2*(g[o[:2]])+8*val(o),o) for o in t),reverse=True)
        for a,o in z[1:]:
            if z[0][0]-a<=64*6 and o[2]==z[0][1][2] and o[:2]!=z[0][1][:2]: tied.add(tuple(sorted((o[:2],z[0][1][:2]))))
    # only the types that matter for the tuning
    val0=bound(gg,H); print("bound - value of the reference:",(val0-(F64+8*d)*1000//64)/1000,"cells; tied pairs",sorted(tied))
    for rnd in range(3):
        old=val0
        for u,v in sorted(tied):
            def f(t):
                L[v]+=t; L[u]-=t; q=weights(); h=sum(m*q[x] for x,m in L.items()); r=bound(q,h); L[v]-=t; L[u]+=t; return r
            step=s; t0=0; best=val0
            while step:
                for t in (t0-step,t0+step):
                    r=f(t)
                    if r<best: best,t0=r,t; break
                else: step//=2
            L[v]+=t0; L[u]-=t0; val0=best
        if tied: print("tuned:",(val0-(F64+8*d)*1000//64)/1000)
        if old-val0<50: break
    line=[d]+[z for (a,c),m in sorted(L.items()) if m and a for z in (a,c,m)]+[0,0,s]
    open(sys.argv[1],"w").write(" ".join(map(str,line))+"\n")
main()
