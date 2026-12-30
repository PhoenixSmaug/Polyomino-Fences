"""writes fig/fence.tex, fig/box.tex, fig/pieces.tex and tab-scores.tex"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import csv, math
from fractions import Fraction as Fr
from classes import *
H=Fr(1,2); PC=grow(6)
g=lambda t:'%g'%float(t)
def num(t):
    t=Fr(t); n,f=divmod(abs(t),1); assert f in (0,H); return ('-' if t<0 else '')+(str(n) if n or not f else '')+(r'\half' if f else '')
def width(P): return max(max(x for x,_ in P),max(y for _,y in P))+1
def info(P):
    """class, (a,b), J, s, s', path"""
    for k in (6,5,4):
        m=mono(P,k)
        if m: break
    best=None
    for (a,b),_,js,c in m:
        J=max(js)
        if k==6: s=183+{(5,0):42,(4,1):12,(3,2):0}[a,b]+J; t={(5,0):219,(4,1):191,(3,2):181}[a,b]+J
        if k==5: s=Fr(305,2)+{(4,0):35,(3,1):6,(2,2):0}[a,b]+J; t=s-{(4,0):5,(3,1):3,(2,2):0}[a,b]
        if k==4: s=(150 if b==0 else 124)+J; t=s-(4 if b==0 else 2)
        r=(s,(a,b),J,t,c)
        if best is None or r[0]>best[0]: best=r
    s,ab,J,t,c=best
    if width(P)==4 and ab==(2,2): t=Fr(148)
    return k,ab,J,Fr(s),Fr(t),c
INF=sorted([(-info(P)[0],)+(-info(P)[3],)+(P,)+info(P) for P in PC])
if __name__=='__main__':
    # ---- pieces and table
    o=[]; rows=[]
    for n,(_,_,P,k,ab,J,s,t,c) in enumerate(INF,1):
        P=set(P)
        if max(x for x,_ in P)<max(y for _,y in P): P={(y,x) for x,y in P}; c=[(y,x) for x,y in c]
        X=max(x for x,_ in P)+1; Y=max(y for _,y in P)+1; col=(n-1)%7; row=(n-1)//7
        o.append(r'\begin{scope}[shift={(%g,%g)}]'%(col*7+3-X/2,-row*5.6-Y/2))
        for x,y in sorted(P): o.append(r'\cell{%d}{%d}{%s}{}'%(x,y,'pA!55' if (x,y) in c else 'pB!55'))
        o.append(r'\draw[midline] '+'--'.join('(%g,%g)'%(x+.5,y+.5) for x,y in c)+';')
        for x,y in (c[0],c[-1]): o.append(r'\fill[black!65] (%g,%g) circle (.13);'%(x+.5,y+.5))
        o.append(r'\end{scope}\node[font=\small] at (%g,%g) {%d};'%(col*7+3,-row*5.6-2.25,n)); rows.append((n,ab,k,J,width(P),s,t))
    open('fig/pieces.tex','w').write('\n'.join(o)+'\n')
    grp=[]
    for r in rows:
        if grp and grp[-1][1]==r[1:]: grp[-1][0].append(r[0])
        else: grp.append([[r[0]],r[1:]])
    L=[]; last=None
    for ns,(ab,k,J,M,s,t) in grp:
        if last and k!=last: L[-1]+='[3pt]'
        last=k; nn=str(ns[0]) if len(ns)==1 else '%d, %d'%tuple(ns) if len(ns)==2 else '%d--%d'%(ns[0],ns[-1])
        L.append(' & '.join([nn,str(len(ns)),'$%d$'%k,'$(%d,%d)$'%ab]+['$%s$'%num(z) for z in (J,M,s,t)])+r'\\')
    open('tab-scores.tex','w').write('\n'.join(L)+'\n'); print('\n'.join(L)); print('sums',sum(r[4] for r in rows),sum(r[5] for r in rows),sum(r[6] for r in rows))
    # ---- fence
    G=[list(map(int,r)) for r in csv.reader(open('6omino-1597.csv'))]; h=len(G); w=len(G[0])
    cell={(x,h-1-y):G[y][x] for y in range(h) for x in range(w) if G[y][x]}
    free=lambda z:z not in cell and -1<=z[0]<=w and -1<=z[1]<=h
    comp=[]; seen=set()
    for s0 in [(x,y) for x in range(-1,w+1) for y in range(-1,h+1)]:
        if not free(s0) or s0 in seen: continue
        st=[s0]; seen.add(s0); C=set(st)
        while st:
            x,y=st.pop()
            for i in(-1,0,1):
                for j in(-1,0,1):
                    n=(x+i,y+j)
                    if free(n) and n not in seen: seen.add(n); C.add(n); st.append(n)
        comp.append(C)
    reg=max((C for C in comp if (-1,-1) not in C),key=len); assert len(reg)==1597
    pcs={}; [pcs.setdefault(v,set()).add(z) for z,v in cell.items()]
    assert sorted(canon(tuple(P)) for P in pcs.values())==PC
    rv={(x+i,y+j) for x,y in reg for i in(0,1) for j in(0,1)}
    N=35; cols=['pA','pB','pC','pD','pE']; no={P:n for n,(_,_,P,*_) in enumerate(INF,1)}; order=[no[canon(tuple(pcs[i]))] for i in range(1,N+1)]
    def shared(A,B):
        for x,y in A:
            for d in D4:
                if (x+d[0],y+d[1]) in B: yield (Fr(2*x+1+d[0],2),Fr(2*y+1+d[1],2)),(((x+max(d[0],0),y),(x+max(d[0],0),y+1)) if d[0] else ((x,y+max(d[1],0)),(x+1,y+max(d[1],0))))
    pts=[];att=[]
    for i in range(1,N+1):   # joint between i and i+1: the shared edge with an end point on the region
        E=[e for e in shared(pcs[i],pcs[i%N+1]) if set(e[1])&rv]; assert len(E)==1,(i,E); pts.append(E[0][0]); att.append(E[0][1])
    V=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(pts[-1:]+pts[:-1],pts)]; ar=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(pts,pts[1:]+pts[:1]))/2
    if ar<0: V=[(-x,-y) for x,y in V]
    out=[]
    for y in range(h):
        r=sorted(x for x,yy in reg if yy==y)
        while r:
            j=1
            while j<len(r) and r[j]==r[0]+j: j+=1
            out.append(r'\fill[region] (%d,%d) rectangle (%d,%d);'%(r[0],y,r[0]+j,y+1)); r=r[j:]
    for z,v in sorted(cell.items()): out.append(r'\fill[%s,draw=%s,line width=.2pt] (%d,%d) rectangle ++(1,1);'%(cols[v%5],cols[v%5],*z))
    for (x,y),v in sorted(cell.items()):
        for d,e in (((1,0),((x+1,y),(x+1,y+1))),((-1,0),((x,y),(x,y+1))),((0,1),((x,y+1),(x+1,y+1))),((0,-1),((x,y),(x+1,y)))):
            u=cell.get((x+d[0],y+d[1]))
            if u!=v and (u is None or v<u): out.append(r'\draw[outline] (%d,%d)--(%d,%d);'%(*e[0],*e[1]))
    for a,b in att: out.append(r'\draw[attach] (%d,%d)--(%d,%d);'%(*a,*b))
    open('fig/fence.tex','w').write('\n'.join(out)+'\n')
    rows_=[sum(1 for z in reg if z[1]==y) for y in range(h-1,-1,-1)]; print('rows',','.join(str(r) for r in rows_ if r)); print('order',order)
    W=sorted([(x-y,x+y) for x,y in V],key=lambda v:math.atan2(v[1],v[0])%(2*math.pi)); print('area',ar)
    # convex polygon in the box
    Q=[(Fr(0),Fr(0))]
    for a,b in W: Q.append((Q[-1][0]+a,Q[-1][1]+b))
    assert Q[-1]==(0,0); Q.pop(); x0=min(a for a,_ in Q); y0=min(b for _,b in Q); Q=[(a-x0,b-y0) for a,b in Q]; LP=max(a for a,_ in Q); LQ=max(b for _,b in Q)
    K2=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(Q,Q[1:]+Q[:1]))/2; m=sum(max(abs(x),abs(y)) for x,y in V); print('LP LQ m',LP,LQ,m,'2area(K)',K2,'2 area polygon',2*abs(ar),'sum Delta',1597-abs(ar))
    o=[r'\draw[black!55] (0,0) rectangle (%s,%s);'%(g(LP),g(LQ))]; Cs=[]
    for (cx,cy),colr,t in (((LP,0),'arcE',(1,1)),((LP,LQ),'arcN',(-1,1)),((0,LQ),'arcW',(-1,-1)),((0,0),'arcS',(1,-1))):
        I=[i for i in range(N) if W[i][0]*t[0]>0 and W[i][1]*t[1]>0]; s0=next(i for i in I if (i-1)%N not in I); ch=[Q[s0]]; j=s0
        while j in I: j=(j+1)%N; ch.append(Q[j])
        po=ch+[(Fr(cx),Fr(cy))]; cut=abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(po,po[1:]+po[:1])))/2; Cs.append(cut)
        ty=sorted(tuple(sorted((int(abs(W[i][0])),int(abs(W[i][1]))))) for i in I); print(colr,cut,'Z',sum(p for p,_ in ty),ty)
        o.append(r'\fill[%s!25] '%colr+'--'.join('(%s,%s)'%(g(a),g(b)) for a,b in po)+'--cycle;')
        o.append(r'\node[%s!80!black,font=\small] at (%g,%g) {$%s$};'%(colr,float(cx+(LP/2-cx)*Fr(16,100)),float(cy+(LQ/2-cy)*Fr(16,100)),num(cut)))
    print('corners',Cs,sum(Cs),LP*LQ-K2)
    o.append(r'\draw[line width=.7pt,blue!70!black] '+'--'.join('(%s,%s)'%(g(a),g(b)) for a,b in Q)+'--cycle;')
    for a,b in Q: o.append(r'\fill[blue!70!black] (%s,%s) circle (.45);'%(g(a),g(b)))
    open('fig/box.tex','w').write('\n'.join(o)+'\n')
