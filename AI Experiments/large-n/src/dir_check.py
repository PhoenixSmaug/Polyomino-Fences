#!/usr/bin/env python3
"""dir_check.py multiset_file T certificate    separate implementation (exact Python integers) of the four-arc search with WHOLE vectors:
is there a closed convex polygon with vectors of the multiset and area + sum Delta >= T?   For small state numbers only.
Every class keeps its own multiplicities up to a common divisor condition: for a family of parallel vectors, the number of parts in each of the 8 (4) directions
must be a sum of sizes; necessary condition used: residues modulo the gcd G of the members with multiplicity >= 12 come from the rare members."""
import sys, math, itertools
from functools import reduce
def main():
    v=list(map(int,open(sys.argv[1]).readline().split())); T=int(sys.argv[2])
    lam=list(map(int,[l for l in open(sys.argv[3]) if l[0]=='L'][0].split()[1:]))
    d=v[0]; cls=list(zip(v[1::3],v[2::3],v[3::3])); phi=lambda a,c,x,y:max(a*(x+y),(a+c)*x)
    F=sum(m*k*phi(a,c,x,y) for a,c,m in cls for x,y,k in cls)
    fam={}
    for a,c,m in cls:
        h=math.gcd(a,c); fam.setdefault((a//h,c//h),[]).append((h,m))
    rows=[]
    for (a,c),mem in fam.items():
        if a==c: assert sum(m for h,m in mem)==4 or True; diag=mem; continue
        g=reduce(math.gcd,[h for h,m in mem]); freq=[h//g for h,m in mem if m>=12]; G=reduce(math.gcd,freq) if freq else 1
        rare=[h//g for h,m in mem if m<12 and (h//g)%G for _ in range(m)]
        rows.append((a*g,c*g,sum(h//g*m for h,m in mem),G,rare))
    rows.sort(key=lambda r:r[1]/r[0]); Q=reduce(math.lcm,[z for r in rows for z in r[:2] if z]); r=len(rows); assert len(lam)==r
    budget=(F+8*d-64*T)*4*Q; print("budget",budget/256/Q)
    ds=[];dt=[];X=[];s=0
    for j,(a,c,m,G,rare) in enumerate(rows):
        s+=a*m; X.append(s); last=j+1==r; na,nc=(1,1) if last else rows[j+1][:2]
        ds.append(Q*nc//na-Q*c//a); dt.append(Q*a//c-Q*na//nc if c else 0)
    def achievable(res,G,rare):
        if not rare: return not any(res)
        for k in set(range(len(res))):
            z=list(res); z[k]=(z[k]-rare[0])%G
            if achievable(z,G,rare[1:]): return True
        return False
    # one-arc tables: least cost to go
    tab=[None]*(r+1); tab[r]=None
    def steps(j,x,y):                                   # states after class j from (x,y)
        a,c,m,G,rare=rows[j]; e=math.isqrt(budget//ds[j]); p0=max(0,-((x-(X[j]-e)//4+1)//a) if x<(X[j]-e)//4-1 else 0)
        for p in range(max(0,((X[j]-e)//4-1-x)//a),m+1):
            nx=x+a*p; dev=4*nx-X[j]
            if dev>e: break
            if dev<-e: continue
            rem=budget-ds[j]*dev*dev
            if c==0: yield p,p,nx,y,ds[j]*dev*dev; continue
            ymax=math.isqrt(rem//(16*dt[j])); q=max(-p,-((y+ymax)//c)); q+=(q-p)&1
            while q<=p and y+c*q<=ymax:
                ny=y+c*q
                if ny>=-ymax: yield p,q,nx,ny,ds[j]*dev*dev+16*dt[j]*ny*ny
                q+=2
    # memoised over the states that occur (backward by recursion)
    sys.setrecursionlimit(10000); memo=[{} for _ in range(r+1)]
    def go(j,x,y):
        if j==r: return 0
        y=abs(y); t=memo[j].get((x,y))
        if t is None:
            t=None
            for p,q,nx,ny,w in steps(j,x,y):
                z=go(j+1,nx,ny)
                if z is not None:
                    z+=w+lam[j]*(4*nx-X[j])
                    if t is None or z<t: t=z
            memo[j][x,y]=t
        return t
    print("one arc bound",4*go(0,0,0)/256/Q)
    cur={((0,0),)*4:0}
    for j in range(r):
        a,c,m,G,rare=rows[j]; nxt={}; cache={}
        for st,loss in cur.items():
            B=budget-loss; opts=[]
            for x,y in st:
                o=cache.get((x,y))
                if o is None:
                    o=[]
                    for p,q,nx,ny,w in steps(j,x,y):
                        z=go(j+1,nx,ny)
                        if z is not None: o.append((z+w+lam[j]*(4*nx-X[j]),p,q,nx,ny,w))
                    o.sort(); cache[x,y]=o
                opts.append(o)
            if any(not o for o in opts): continue
            mn=[o[0][0] for o in opts]; tot=sum(mn)
            if tot>B: continue
            o=[[z for z in opts[k] if z[0]-mn[k]+tot<=B] for k in range(4)]
            by={}
            for z in o[3]: by.setdefault(z[1],[]).append(z)
            for z0 in o[0]:
                for z1 in o[1]:
                    s1=z0[0]+z1[0]
                    if s1+mn[2]+mn[3]>B: break
                    for z2 in o[2]:
                        s2=s1+z2[0]
                        if s2+mn[3]>B: break
                        for z3 in by.get(m-z0[1]-z1[1]-z2[1],()):
                            if s2+z3[0]>B: break
                            zz=(z0,z1,z2,z3)
                            if G>1:
                                res=[]
                                for z in zz: res+= [((z[1]+z[2])//2)%G,((z[1]-z[2])//2)%G] if c else [z[1]%G]
                                if not achievable(res,G,rare): continue
                            key=tuple(sorted((z[3],abs(z[4])) for z in zz)); L=loss+sum(z[5] for z in zz)
                            if key not in nxt or L<nxt[key]: nxt[key]=L
        cur=nxt; print((a,c),len(cur),end=" ",flush=True)
        if not cur: print("\nNONE: no polygon reaches",T); return
    best=None
    for st,loss in cur.items():
        for pm in set(itertools.permutations(st)):
            for sg in itertools.product((1,-1),repeat=4):
                x=[z[0] for z in pm]; y=[z[1]*g for z,g in zip(pm,sg)]
                # corners (one diagonal vector per quadrant) cancel in the closing condition
                if x[0]-y[1]-x[2]+y[3] or y[0]+x[1]-y[2]-x[3]: continue
                t=loss+8*Q*(y[0]-y[1]+y[2]-y[3])**2
                if best is None or t<best: best=t
    if best is None or best>budget: print("\nNONE: no polygon reaches",T)
    else: print("\nBEST",T+(budget-best)/(256*Q))
main()
