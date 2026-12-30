#!/usr/bin/env python3
"""Test of the construction in Lemma "balanced polygon" on the multisets of the nearly optimal selections for n = 10..20 and on random multisets.
The program follows the proof (ties and free choices at random) and checks with exact integers:
  * the ranges in steps 1 and 2, |p|,|q| < 3n, at most 3 replacements by m for each of p, q (n >= 50), at most 10 replacements, enough vectors,
  * closed polygon, correct multiset, order by direction with at most one exchange, the chain of attachment edges, statement (d),
  * the loss identity against a direct computation of F(M) and of the polygon area (shoelace formula), loss <= right side of the bound (n >= 50).
Coordinates are doubled.  Usage: balance_test.py [seconds for the random multisets]"""
import os, random, sys, time
from fractions import Fraction as Fr
from common import need, finish, HERE

ROT = lambda v, k: v if k == 0 else ROT((-v[1], v[0]), k - 1)
def fr(k, x, y): return ROT((x, y), k)                                                       # frame of arc k -> plane
def params(n):
    m = n if n % 2 else n - 1
    return m, (m + 1) // 2, (m - 1) // 2
R2, R3 = Fr(14142136, 10**7), Fr(17320509, 10**7)                                            # > sqrt 2, > sqrt 3
assert R2**2 > 2 and R3**2 > 3
KAPPA = 1 + 3 * R2 / 2
def bound(n, E=False):
    """right side of the bound for the loss of the polygon; E: with 2n^2 for the last term, the function E(n) of the proof"""
    m, al, be = params(n)
    Nx = KAPPA * n + 8 * R2 * al + R3 / 4 * (n + 1); Ny = 2 * be + R2 * n + 8 * R2 * be + Fr(n - 1, 2)
    last = Fr(2 * n * n) if E else (4 * be + 2 * n + Fr(1, 2))**2 / 8
    k2 = (1 + Fr(3, 2) * Fr(14142135, 10**7))**2                                             # lower bound, for the term with the minus sign
    return Fr(n * n, 4) * (Fr(4, 3) + Fr(2, 3) * KAPPA**2 - k2 / al + (1 + R2)**2) + Nx**2 / (4 * al) + Ny**2 / (4 * be) + last + Fr(n, 2)
def phi(a, c, b, d): return max(a * (b + d), (a + c) * b)
def identity(M, cnt):
    """right side of the loss identity for the convex polygon with cnt[v] copies of v, undoubled"""
    allc = sorted((v for v in M if v[0] > v[1] and M[v]), key=lambda v: (Fr(v[1], v[0]), v[0])); x = [0] * 4; y = [0] * 4; X = 0; t4 = Fr(0)
    for j, (a, c) in enumerate(allc):
        for k in range(4):
            p, q = cnt.get(fr(k, a, c), 0), cnt.get(fr(k, a, -c), 0) if c else 0
            x[k] += a * (p + q); y[k] += c * (p - q)
        X += a * M[a, c]; s = Fr(c, a); nx = allc[j + 1] if j + 1 < len(allc) else (1, 1)
        t4 += (Fr(nx[1], nx[0]) - s) * sum(Fr(4 * t - X, 4)**2 for t in x)
        if c: t4 += (1 / s - Fr(nx[0], nx[1])) * sum(t * t for t in y)
    for v, t in cnt.items():
        if t and abs(v[0]) == abs(v[1]): y[{(1, 1): 0, (-1, 1): 1, (-1, -1): 2, (1, -1): 3}[(v[0] > 0) - (v[0] < 0), (v[1] > 0) - (v[1] < 0)]] += t * abs(v[0])
    return (t4 + Fr((y[0] - y[1] + y[2] - y[3])**2, 2)) / 4

def construct(n,pure,plus,minus,second=None,rnd=random,strict=True):
    m,al,be=params(n); A,B=2*al,2*be; st=(A,B)
    N=len(minus)+(second=='-'); P=len(plus)+(second=='+'); assert P==N+4
    M=dict(pure)
    for b in plus+minus: M[(b,b)]=M.get((b,b),0)+1
    if second: assert n%2==0; M[(n+1,n-1)]=1
    # --- type (C)
    pl=[(b,0) for b in plus]+([(n,1)] if second=='+' else []); mi=[(b,0) for b in minus]+([(n,1)] if second=='-' else [])
    rnd.shuffle(pl); rnd.shuffle(mi)
    C=[[[pl[i]],[]] for i in range(4)]; Z=[pl[i][0] for i in range(4)]
    for u,w in zip(pl[4:],mi):
        k=min(range(4),key=lambda k:(Z[k],rnd.random())); C[k][0].append(u);C[k][1].append(w);Z[k]+=u[0]+w[0]
    diag=[0]*4; dcount=[{} for _ in range(4)]
    cnt={}  # (class) -> 4 x {+c,-c} counts
    x=[0]*4;y=[0]*4
    for (a,c),k in sorted(pure.items(),key=lambda t:(Fr(t[0][1],t[0][0]) if t[0][0] else 0,rnd.random())):
        assert a%2==0 and c%2==0 and a>0 and a+c<=2*n
        if a==c:
            for _ in range(k%4):
                j=min(range(4),key=lambda j:(Z[j],rnd.random())); Z[j]+=a; dcount[j][a]=dcount[j].get(a,0)+1
            for j in range(4): dcount[j][a]=dcount[j].get(a,0)+k//4; Z[j]+=k//4*a
            continue
        q,r=divmod(k,8)
        d=[[q,q] for _ in range(4)]
        for j in range(4): x[j]+=2*q*a
        for _ in range(r):
            j=min(range(4),key=lambda j:(x[j],rnd.random())); s=0 if (y[j]<0 or (y[j]==0 and rnd.random()<.5)) else 1
            d[j][s]+=1; x[j]+=a; y[j]+=c*(1-2*s)
        assert max(x)-min(x)<=2*n and all(abs(t)*(a+c)<=2*n*c for t in y)
        cnt[(a,c)]=d
    assert max(Z)-min(Z)<=2*n
    sec=None
    if second:
        for k in range(4):
            for sg in (0,1):
                if (n,1) in C[k][sg]: sec=(k,sg)
    S=[0,0]
    def add(v,t=1): S[0]+=v[0]*t; S[1]+=v[1]*t
    for cl,d in cnt.items():
        for k in range(4):
            add(fr(k,cl[0],cl[1]),d[k][0]); add(fr(k,cl[0],-cl[1]),d[k][1])
    for k in range(4):
        add(fr(k,1,1),Z[k])       # second counted as (n,n) here
        if sec and sec[0]==k: add(fr(k,-1,1))   # second vector = fr(k,n-1,n+1)
    assert S[0]%2==0 and S[1]%2==0 and (S[0]+S[1])%4==0,S
    p=(S[0]+S[1])//4; q=(S[0]-S[1])//4         # undoubled p(1,1)+q(1,-1)
    assert abs(p)<3*n and abs(q)<3*n
    p0,q0=p,q; moves=steep=longc=0; dec={}
    def move(cl,src,dst,t):   # src,dst = (arc, 0/1)
        nonlocal moves,steep,longc
        d=cnt[cl]; d[src[0]][src[1]]-=t; d[dst[0]][dst[1]]+=t; assert d[src[0]][src[1]]>=0,('supply',cl); moves+=t; steep+=t if cl==st else 0; longc+=t if cl!=st else 0
        if cl!=st: dec[(cl,src)]=dec.get((cl,src),0)+t
    # (a,c)->(c,a) in quadrant NE: arc0+ -> arc1-  : shift (a-c)(-1,1), lowers q by a-c
    # opposite: arc1- -> arc0+ raises q.  quadrant SE: (a,-c)=arc0- ; (c,-a)=arc3+
    # (c,-a)->(a,-c): raises p by a-c.
    def swapq(cl,s,t=1): move(cl,(0,0),(1,1),t) if s<0 else move(cl,(1,1),(0,0),t)
    def swapp(cl,s,t=1): move(cl,(3,0),(0,1),t) if s>0 else move(cl,(0,1),(3,0),t)
    # flips by m: p: (al,be)=arc0+ -> (-be,-al)=arc3-   lowers p by m ; q: (al,-be)=arc0- -> (-be,al)=arc1+ lowers q by m
    f=[0,0]
    for w,val in ((0,p),(1,q)):
        t=(abs(val)+be)//m; sgn=1 if val>0 else -1; f[w]=t; assert t<=3 or not strict
        X,Y=((0,0),(3,1)) if w==0 else ((0,1),(1,0))
        if sgn>0: move(st,X,Y,t)
        else: move(st,Y,X,t)
        if w==0:p-=sgn*t*m
        else:q-=sgn*t*m
    for w,val in ((0,p),(1,q)):
        assert abs(val)<=be
        if val==0: continue
        sw=swapp if w==0 else swapq; s=-1 if val>0 else 1; e=abs(val)
        if (e-n)%2: sw(st,s); e-=1
        if e:
            c=(n-e)//2; assert 4*c>n
            sw((2*(n-c),2*c),s)
    # --- order: arc k = [ -c .. increasing slope .. +c ], corner
    seq=[]  # runs (vector,count,kind)  kind V/H (attachment edges), '+','-'
    exch=0
    for k in range(4):
        kind='VH'[k%2]
        items=[(Fr(-cl[1],cl[0]),cl,1) for cl in cnt]+[(Fr(cl[1],cl[0]),cl,0) for cl in cnt if cl[1]]
        run=[]
        for sl,cl,sg in sorted(items):
            t=cnt[cl][k][sg] if cl[1] else cnt[cl][k][0]+cnt[cl][k][1]
            run.append((fr(k,cl[0],int(sl*cl[0])),t,kind))
        seq+=run
        ps,ms=list(C[k][0]),list(C[k][1]); assert len(ps)==len(ms)+1
        pre=[(fr(k,a,a),t,kind) for a,t in dcount[k].items()]
        if sec and sec[0]==k:
            L=C[k][sec[1]]; L2=ps if sec[1]==0 else ms; L2.remove((n,1)); L2.append((n,1)); exch=sec[1]
        cs=[]
        for i in range(len(ps)):
            for lst,ch in ((ps,'+'),(ms,'-')):
                if i<len(lst):
                    b,s2=lst[i]; cs.append((fr(k,n-1,n+1) if s2 else fr(k,b,b),1,ch))
        seq+=pre+cs
    # --- independent checks
    P0=[0,0];ar=0;tot={}
    for v,t,kd in seq:
        assert t>=0
        ar+=t*(P0[0]*v[1]-P0[1]*v[0]); P0[0]+=t*v[0];P0[1]+=t*v[1]
        cl=tuple(sorted(map(abs,v),reverse=True)); tot[cl]=tot.get(cl,0)+t
    assert P0==[0,0]; assert {k:v for k,v in tot.items() if v}=={k:v for k,v in M.items() if v}
    # sorted by direction except for one neighbouring exchange (cross product between consecutive nonzero runs)
    nz=[r for r in seq if r[1]]; bad=[(u,v) for u,v in zip(nz,nz[1:]+nz[:1]) if u[0][0]*v[0][1]-u[0][1]*v[0][0]<0]
    assert len(bad)==exch and all(abs(u[0][0])!=abs(u[0][1]) and u[2]=='-' and v[2]=='+' and abs(v[0][0])==abs(v[0][1]) for u,v in bad)
    # edges chain: V->V, H->H, + V->H at corners NE/SW, etc.
    typ='V'
    for v,t,kd in nz:
        if kd in 'VH': assert kd==typ
        else: typ='H' if typ=='V' else 'V'
    assert typ=='V'
    cls=list(M.items())
    F16=sum(k*l*phi(*u,*w) for u,k in cls for w,l in cls)   # 16F in doubled coordinates: factor 4
    F8=Fr(F16,16*4); area=Fr(ar,2*4); loss=F8-area; assert loss>=0
    cn={}
    for v,t,kd in seq: cn[v]=cn.get(v,0)+t
    # loss identity for the convex polygon; the exchange costs b (undoubled)
    exl=sum(Fr(abs(v[0][0]),2) for u,v in bad); assert identity(M,cn)==4*(loss-exl),'identity'
    for (cl,src),t in dec.items(): assert t<=1 and Fr(cl[1],2)>Fr(n,4)
    for (a,c),k in pure.items():
        if a>c and (a,c)!=st:
            for kk in range(4):
                if c==0: assert sum(cnt[(a,c)][kk])>=2*(k//8)
                else:
                    for sg in (0,1): assert cnt[(a,c)][kk][sg]>=k//8-dec.get(((a,c),(kk,sg)),0)
    assert steep<=10 and longc<=2 and moves<=10
    mst=min(min(r) for r in cnt[st])
    return dict(loss=loss,ratio=float(loss)/n**2,p=p0,q=q0,flips=f,moves=moves,steep=steep,long=longc,minsteep=mst)
def rnd(n,mode,rng):
    m,al,be=params(n); st=(2*al,2*be); pure={}
    for a in range(1,n+1):
        for c in range(0,min(a,n-a)+1):
            if a==c:
                if mode!='nodiag' and rng.random()<.3: pure[(2*a,2*a)]=rng.randint(1,3 if mode!='diag' else 40)
                continue
            if c*al>be*a: continue
            r=rng.randint(1,7)
            if mode=='mod': k=8*rng.randint(0,3)+r
            elif mode=='seven': k=7
            elif mode=='one': k=1
            elif mode=='dominant': k=rng.choice([0,r])
            elif mode=='outer': k=r if a+c>=n-1 else 0
            elif mode=='flat': k=r if 3*c<=a else 0
            else: k=rng.choice([0,rng.randint(0,40),rng.randint(0,10**6)])
            if a+c==n and 4*c>n: k=8*rng.randint(1,3)+(k%8)
            if k: pure[(2*a,2*c)]=k
    if mode=='dominant':
        a=rng.randint(n//2+1,n-1); pure[(2*a,2*rng.randint(0,min(n-a,a-2)))]=10**9+rng.randint(0,7)
    pure[st]=100*n*n+rng.randint(1,8)+pure.get(st,0)%8
    N=rng.choice([0,0,1,2,5,n,7*n]); half=lambda: 2*rng.randint(0,(n-1)//2)+1
    lo=mode=='diag'
    pl=[half() if not lo else rng.choice([1,2*((n-1)//2)+1]) for _ in range(N+4)]; mi=[half() for _ in range(N)]
    s=None
    if n%2==0:
        s=rng.choice([None,'+','-'] if N else [None,'+'])
        if s=='+': pl.pop()
        if s=='-': mi.pop()
    par=sum((a+c)//2*k for (a,c),k in pure.items())+sum(b+1 for b in pl+mi)+((n+1) if s else 0)
    if par%2: pure[st]+=1      # sum of the parities B must be even; steep class has a+c=m odd
    return pure,pl,mi,s

if __name__ == "__main__":
    random.seed(1); ok = True; worst = 0; print("  n   exact gap   largest loss of the polygon in 20 runs   loss/n^2")
    for l in open(os.path.join(HERE, "data", "multisets.txt")):
        if l[0] == "#": continue
        t = list(map(int, l.split())); n, f = t[:2]
        if n < 10: continue
        M = {(t[i], t[i + 1]): t[i + 2] for i in range(3, len(t), 3)}; M.pop((0, 0), None)
        val = Fr(sum(p * q * phi(*v, *w) for v, p in M.items() for w, q in M.items()), 64) + Fr(t[2], 8)
        pure = {v: k for v, k in M.items() if v[0] % 2 == 0}; mixed = [v[0] for v, k in M.items() if v[0] % 2 and v[0] == v[1] for _ in range(k)]
        sec = sum(k for v, k in M.items() if v[0] % 2 and v[0] != v[1]); N = (len(mixed) + sec - 4) // 2; big = 0
        for _ in range(20):
            random.shuffle(mixed); s = random.choice("+-" if N else "+") if sec else None; z = N + 4 - (s == "+")
            R = construct(n, pure, mixed[:z], mixed[z:], s, strict=False); big = max(big, R["loss"]); ok &= R["loss"] >= val - f
        worst = max(worst, big / n**2); print("  %2d  %9.4f  %12.4f %24.4f" % (n, val - f, big, big / n**2))
    need(ok, "real multisets, n = 10..20: all assertions, loss identity; largest loss / n^2 = %.2f" % worst)
    rng = random.Random(5); worst = 0; cntr = 0; T = float(sys.argv[1]) if len(sys.argv) > 1 else 25; t0 = time.time()
    modes = ["mod", "seven", "one", "dominant", "outer", "flat", "nodiag", "diag", "big"]
    while time.time() - t0 < T or cntr < 36:
        n = rng.choice([50, 51, 52, 53, 60, 61]); R = construct(n, *rnd(n, modes[cntr % 9], rng), rnd=rng); cntr += 1
        assert R["loss"] <= bound(n) and R["minsteep"] > 12 * n * n and max(R["flips"]) <= 3; worst = max(worst, R["ratio"])
    need(True, "%d random multisets, n = 50..61: all assertions, loss identity; largest loss / n^2 = %.2f" % (cntr, worst))
    finish()
