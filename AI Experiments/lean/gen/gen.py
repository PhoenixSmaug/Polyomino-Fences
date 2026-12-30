#!/usr/bin/env python3
"""gen.py n [T]: (untrusted) parameters for the Lean check of the upper bound: reference shape, break points, multipliers.
Writes Fences/Data{n}.lean. Only the check in Lean decides whether the data are good."""
import sys, math, os, subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); UB=HERE+'/../../upper-bound/'
OPT={5:128,6:1597,7:19733,8:279378,9:4010382,10:60946897,11:935299524,12:14634455888,13:229946898210,14:3637981626331,15:57696722580881}
MU=int(os.environ.get('MU','19'))
def phi(a,c,b,e): return max(a*(b+e),(a+c)*b)
def polys(n):
    S={frozenset([(0,0)])}
    for _ in range(n-1):
        N=set()
        for P in S:
            for x,y in P:
                for q in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                    if q not in P: N.add(canon(P|{q}))
        S=N
    return sorted(map(sorted,S))
def canon(P):
    best=None
    for s in range(8):
        Q=[]
        for x,y in P:
            if s&1:x=-x
            if s&2:y=-y
            if s&4:x,y=y,x
            Q.append((x,y))
        mx=min(x for x,y in Q);my=min(y for x,y in Q)
        Q=tuple(sorted((x-mx,y-my) for x,y in Q))
        if best is None or Q<best: best=Q
    return frozenset(best)
D=[(1,0),(0,1),(-1,0),(0,-1)]
def quad(v,k): x,y=v; return [(x,y),(x-1,y),(x-1,y-1),(x,y-1)][k%4]
def options(P):
    P=set(P); bd=[(v,h) for x,y in P for v,h in (((x,y),1),((x,y+1),0),((x+1,y+1),3),((x+1,y),2)) if quad(v,h) not in P]
    def nx(d):
        (x,y),h=d; w=(x+D[h][0],y+D[h][1])
        if quad(w,h+3) not in P: return (w,(h+3)%4),-1
        if quad(w,h) not in P: return (w,h),0
        return (w,(h+1)%4),1
    res={(0,0,0,0):0}
    for a in bd:
        (x,y),h=a; mx=2*x+D[h][0]; my=2*y+D[h][1]; ex,ey=x+D[h][0],y+D[h][1]
        rx,ry=2*ex-mx,2*ey-my; s0=ex+ey; cr=0; DD=2; cur=a
        while True:
            b,t=nx(cur); DD+=t
            if b==a: break
            (x,y),h=b; vx,vy=2*x+D[h][0]-mx,2*y+D[h][1]-my
            d=cr+rx*vy-ry*vx; k=(max(abs(vx),abs(vy)),min(abs(vx),abs(vy)),DD,(x+y-s0)%2)
            if d>res.get(k,-10**9): res[k]=d
            qx,qy=2*(x+D[h][0])-mx,2*(y+D[h][1])-my; cr+=rx*qy-ry*qx; rx,ry=qx,qy; cur=b
    return [(k[0],k[1],k[2],k[3],d) for k,d in res.items()]
def main():
    n=int(sys.argv[1]); T=int(sys.argv[2]) if len(sys.argv)>2 else OPT[n]+1
    ref=[int(t) for t in open(UB+f'reference/n{max(n,6)}.txt').read().split()[1:]]
    L=[tuple(ref[i:i+3]) for i in range(0,len(ref),3)]
    os_=[options(P) for P in polys(n)]
    if n==5:
        for _ in range(30):
            H=sum(m*k*phi(a,c,b,e) for a,c,m in L for b,e,k in L); g=lambda a,c: sum(m*phi(a,c,b,e) for b,e,m in L)
            M={}
            for o in os_:
                b=max(o,key=lambda o:2*g(o[0],o[1])+8*(o[4]-MU*o[2])*1.0)   # derivative of Phi at L
                if b[0]: M[b[:2]]=M.get(b[:2],0)+1
            N=sorted((a,c,m) for (a,c),m in M.items())
            if N==L: break
            L=N
    H=sum(m*k*phi(a,c,b,e) for a,c,m in L for b,e,k in L); g=lambda a,c: sum(m*phi(a,c,b,e) for b,e,m in L)
    sc=[[(g(o[0],o[1]),8*H*(o[4]-MU*o[2])) for o in l] for l in os_]
    Gmax=sum(max(s[0] for s in l) for l in sc)+1
    def bud(l,u): return sum(max((l+u)*s[0]+s[1] for s in o) for o in sc)+32*H*MU-l*u-64*H*T
    short=float(os.environ.get('SHORT','1')); W=int(math.sqrt(64*H*4*short/50))
    br=[0]
    def rec(l,u):
        if bud(l,u)<0 or u-l<=W: br.append(u); return
        m=(l+u)//2; rec(l,m); rec(m,u)
    rec(0,Gmax)
    br2=[0]                      # join intervals without solutions
    for x in br[1:]:
        if len(br2)>=2 and bud(br2[-2],br2[-1])<0 and bud(br2[-2],x)<0: br2[-1]=x
        else: br2.append(x)
    bits=len(os_).bit_length()+1; A=max(o[0] for l in os_ for o in l)
    live=[(l,u) for l,u in zip(br2,br2[1:]) if bud(l,u)>=0]
    print(f'n={n} T={T} H={H} L={L} intervals {len(br2)-1}, with budget {len(live)}, max budget {max([bud(l,u)/64/H for l,u in live],default=0):.2f} cells',file=sys.stderr)
    cl=lambda t:'['+', '.join('⟨%d, %d, %d⟩'%x for x in t)+']'
    cert=[]
    cf=os.path.join(HERE,f'cert{n}.txt'); cf=cf if os.path.exists(cf) else UB+f'certificates/n{n}.txt'
    if os.path.exists(cf):
        ls=open(cf).read().splitlines()
        for i in range(0,len(ls)-1,2):
            m=[int(t) for t in ls[i].split()[2:]]; lam=ls[i+1].split()[1:]
            if any(x!='0' for x in lam): cert.append((sorted(tuple(m[j:j+3]) for j in range(0,len(m),3)),lam))
    out=f'''import Fences.Compute

/-! Parameters for the check of the upper bound for n = {n}, written by gen/gen.py. Nothing in this file has to be trusted. -/

namespace Fences.Data{n}

def P : Par := ⟨{cl(L)}, {H}, {MU}, {bits}, {T}⟩
def A : Nat := {A}
def R : Nat := {os.environ.get('RR','40')}
def br : List Int := [{', '.join(map(str,br2))}]
def cert : List (List Cls × List Int) := [{', '.join('('+cl(m)+', ['+', '.join(l)+'])' for m,l in cert)}]

end Fences.Data{n}
'''
    open(os.path.join(HERE,f'../Fences/Data{n}.lean'),'w').write(out)
main()
