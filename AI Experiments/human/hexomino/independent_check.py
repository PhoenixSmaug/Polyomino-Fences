#!/usr/bin/env python3
"""Second check of the numbers in hexomino-fence.tex, written separately from verify.py; it imports nothing from this folder. Exact arithmetic:
options of all 35 pieces from the boundary walk, best scores, exact minimum of the corner area minus the prices, final bounds."""
from fractions import Fraction as F
from collections import Counter
import sys
# --- pieces
def canon(c):
    best=None
    for f in range(8):
        t=[(x,y) for x,y in c]
        if f&4: t=[(-x,y) for x,y in t]
        for _ in range(f&3): t=[(-y,x) for x,y in t]
        a=min(x for x,_ in t); b=min(y for _,y in t); t=tuple(sorted((x-a,y-b) for x,y in t))
        if best is None or t<best: best=t
    return best
S={canon([(0,0)])}
for _ in range(5): S={canon(list(c)+[(x+d,y+e)]) for c in S for x,y in c for d,e in((1,0),(-1,0),(0,1),(0,-1)) if (x+d,y+e) not in c}
P=sorted(S); assert len(P)==35
# --- boundary, clockwise: piece on the right of each unit edge (start, direction)
def walk(c):
    c=set(c); E={}
    for x,y in c:
        for s,d,n in (((x,y),(0,1),(x-1,y)),((x,y+1),(1,0),(x,y+1)),((x+1,y+1),(0,-1),(x+1,y)),((x+1,y),(-1,0),(x,y-1))):
            if n not in c: assert s not in E; E[s]=d          # no pinch
    s=min(E); w=[]
    while True:
        d=E[s]; w.append((s,d)); s=(s[0]+d[0],s[1]+d[1])
        if s==w[0][0]: break
    assert len(w)==len(E); return w                            # one curve: no hole
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
G={(1,3):7,(1,4):F(15,2),(1,5):8,(1,6):F(17,2),(2,6):14,(2,5):13,(2,4):12,(3,6):17,(3,5):15,(4,6):16}
g=lambda p,q:F(G.get((p,q),0))
opts=[]
for c in P:
    w=walk(c); n=len(w); O=set()
    for i in range(n):
        for l in range(1,n):
            e=[w[(i+k)%n] for k in range(l+1)]
            mid=lambda z:(z[0][0]+F(z[1][0],2),z[0][1]+F(z[1][1],2))
            a,b=mid(e[0]),mid(e[-1]); pts=[a]+[z[0] for z in e[1:]]+[b]
            area=sum(det(pts[k],pts[(k+1)%len(pts)]) for k in range(len(pts)))/2
            D=2+sum(det(e[k][1],e[k+1][1]) for k in range(l)); x,y=abs(b[0]-a[0]),abs(b[1]-a[1])
            O.add((x+y,abs(x-y),max(x,y),area,D))
    O.add((0,0,0,F(0),0)); opts.append(O)
def score(o): q,p,mx,d,D=o; return F(61,2)*q+7*p-g(p,q)+2*d+6-F(11,4)*D
M=[max(max(x for x,_ in c),max(y for _,y in c))+1 for c in P]
assert all(o[2]<=M[i]-F(o[4],2) for i in range(35) for o in opts[i] if o[0] or o[3])
sm=[max(map(score,O)) for O in opts]; sf=[max(score(o)-o[1] for o in O if o[2]==M[i]-F(o[4],2)) for i,O in enumerate(opts)]
print('sum M =',sum(M),' sum of best scores =',sum(sm),' full width, s-p =',sum(sf)); print(sorted(Counter(sm).items()))
# --- corner: exact minimum of (area - prices), all multisets with sum of p up to 34 per corner
def corner(w):
    ty=[(p,q) for q in range(1,7) for p in range(1,q+1)]; best=None
    # half corner by sum of p: state (sum p) after types in order of decreasing ratio; C_half = sum_i p_i q_i/2 + sum_{i<j} p_j-later... min products = p_i q_j for q_i/p_i>=q_j/p_j
    ty.sort(key=lambda t:-F(t[1],t[0])); st={0:F(0)}
    for p,q in ty:
        for z in range(0,41-p):                               # unlimited copies; z increasing
            if z in st:
                v=st[z]+F(p*q,2)+z*q-w(p,q)
                if z+p not in st or v<st[z+p]: st[z+p]=v
    return min((st[a]+st[b]+a*b,a,b) for a in st for b in st)  # flat x steep: product of the p sums
for c0,n in ((F(47,2),316),(F(49,2),340)):
    m=corner(lambda p,q:c0*p+g(p,q)); print('corner minimum for price',c0,':',m,' claimed >= -',n); assert m[0]>=-n
const=lambda m:m*m//4-61*m
A=max(const(m)+1264-199+sum(sm) for m in range(108,137)); B=const(137)+1360-199+sum(sf)
print('m = 108..136:',A,'  m = 137:',B,'  m <= 107:',107*107//4+210); assert max(A,B,3072)<3196 and sum(M)-2==137
assert max(2*o[3] for O in opts for o in O)<6
print('ALL PASSED')
