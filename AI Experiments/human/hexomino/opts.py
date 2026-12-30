"""Options of small polyominoes from the boundary walk, independent of the other programs (doubled coordinates, d = 8*Delta).
Run as a program: comparison for the 12 pentominoes with the kernel-checked lists in K5U.lean."""
import re
from itertools import product
def grow(n):
    S={((0,0),)}
    for _ in range(n-1):
        T=set()
        for P in S:
            for x,y in P:
                for q in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                    if q not in P: T.add(canon(P+(q,)))
        S=T
    return sorted(S)
def canon(P):
    best=None
    for sw,sx,sy in product((0,1),(1,-1),(1,-1)):
        Q=[(sx*(y if sw else x),sy*(x if sw else y)) for x,y in P]; mx=min(x for x,_ in Q); my=min(y for _,y in Q)
        t=tuple(sorted((x-mx,y-my) for x,y in Q))
        if best is None or t<best: best=t
    return best
DIR=[(1,0),(0,1),(-1,0),(0,-1)]
def quad(v,k): x,y=v; return [(x,y),(x-1,y),(x-1,y-1),(x,y-1)][k%4]
def options(P):
    P=set(P); X=[c[0] for c in P]
    # lowest leftmost boundary dart: clockwise walk, piece on the right
    darts=[((x+dx,y+dy),h) for x,y in P for dx in(0,1) for dy in(0,1) for h in range(4) if quad((x+dx,y+dy),h+3) in P and quad((x+dx,y+dy),h) not in P]
    def nxt(d):
        v,h=d; w=(v[0]+DIR[h][0],v[1]+DIR[h][1])
        if quad(w,h+3) not in P: return (w,(h+3)%4),-1
        if quad(w,h) not in P: return (w,h),0
        return (w,(h+1)%4),1
    mid=lambda d:(2*d[0][0]+DIR[d[1]][0],2*d[0][1]+DIR[d[1]][1]); end=lambda d:(d[0][0]+DIR[d[1]][0],d[0][1]+DIR[d[1]][1])
    det=lambda p,q:p[0]*q[1]-p[1]*q[0]; res={}
    for a in darts:
        m=mid(a); e=a; D=2; s=0; prev=None; e0=end(a)
        rel=lambda p:(2*p[0]-m[0],2*p[1]-m[1]); r=rel(end(a))
        while True:
            f,t=nxt(e); D+=t
            if f==a: break
            v=(mid(f)[0]-m[0],mid(f)[1]-m[1]); w=f[0]
            d=s+det(r,v); a1,c1=sorted((abs(v[0]),abs(v[1])),reverse=True); B=(w[0]+w[1]-e0[0]-e0[1])%2
            k=(a1,c1,D,B); res[k]=max(res.get(k,-999),d)
            r2=rel(end(f)); s+=det(r,r2); r=r2; e=f
    res[(0,0,0,0)]=max(res.get((0,0,0,0),-999),0)
    return res
P5=grow(5)
def name(P):
    N={'F':[(1,0),(1,1),(1,2),(0,1),(2,2)],'I':[(i,0) for i in range(5)],'L':[(0,0),(1,0),(2,0),(3,0),(3,1)],'N':[(0,0),(1,0),(2,0),(2,1),(3,1)],'P':[(0,0),(1,0),(0,1),(1,1),(0,2)],'T':[(0,2),(1,2),(2,2),(1,1),(1,0)],'U':[(0,0),(1,0),(2,0),(0,1),(2,1)],'V':[(0,0),(1,0),(2,0),(2,1),(2,2)],'W':[(0,0),(1,0),(1,1),(2,1),(2,2)],'X':[(1,0),(0,1),(1,1),(2,1),(1,2)],'Y':[(0,0),(1,0),(2,0),(3,0),(1,1)],'Z':[(0,0),(1,0),(1,1),(1,2),(2,2)]}
    return next(k for k,v in N.items() if canon(tuple(v))==P)
OPT={name(P):options(P) for P in P5}
if __name__=='__main__':
    import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
    t=open('../../lean/Fences/K5U.lean').read()
    L=[]
    for j in range(12):
        s=re.search(r'def o%d : List Tup := \[(.*)\]'%j,t)[1]
        L.append({tuple(int(x) for x in re.findall(r'-?\d+',u))for u in re.findall(r'⟨([^⟩]*)⟩',s)})
    mine=[{(a,c,D,B,d) for (a,c,D,B),d in o.items()} for o in OPT.values()]
    print(len(OPT),'pieces; option lists equal to the kernel-checked ones:',sorted(map(sorted,L))==sorted(map(sorted,mine)))
