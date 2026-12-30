"""reads the 128-cell fence of the paper, checks it, writes fig-fence.tex and fig-box.tex"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import re
from fractions import Fraction as Fr
from words import name, words, alpha, score, P5
from opts import canon
from collections import Counter
src=open('../../paper/fig/fence5.tex').read()
reg={tuple(map(int,m)) for m in re.findall(r'\\fill\[region\] \((-?\d+),(-?\d+)\)',src)}
cells={(int(x),int(y)):c for c,x,y in re.findall(r'\\fill\[(p\w),.*?\] \((-?\d+),(-?\d+)\)',src)}
walls={frozenset(((int(a),int(b)),(int(c),int(d)))) for a,b,c,d in re.findall(r'\\draw\[outline\] \((-?\d+),(-?\d+)\)--\((-?\d+),(-?\d+)\)',src)}
def edge(c,d):
    x,y=c; return {(1,0):frozenset(((x+1,y),(x+1,y+1))),(-1,0):frozenset(((x,y),(x,y+1))),(0,1):frozenset(((x,y+1),(x+1,y+1))),(0,-1):frozenset(((x,y),(x+1,y)))}[d]
D4=[(1,0),(-1,0),(0,1),(0,-1)]
comp={}; pcs=[]
for c in sorted(cells):
    if c in comp: continue
    st=[c]; comp[c]=len(pcs); P=[c]
    while st:
        z=st.pop()
        for d in D4:
            n=(z[0]+d[0],z[1]+d[1])
            if n in cells and n not in comp and edge(z,d) not in walls: comp[n]=len(pcs); st.append(n); P.append(n)
    pcs.append(P)
names=[name(canon(tuple(P))) for P in pcs]
assert sorted(names)==sorted(name(P) for P in P5) and all(len(P)==5 for P in pcs)
# region = 8-component of the free cells
st=[min(reg)]; seen={st[0]}
while st:
    x,y=st.pop(); assert abs(x)<60 and abs(y)<60
    for dx in(-1,0,1):
        for dy in (-1,0,1):
            n=(x+dx,y+dy)
            if n not in cells and n not in seen: seen.add(n); st.append(n)
assert seen==reg and len(reg)==128
att=[tuple(map(int,m)) for m in re.findall(r'\\draw\[attach\] \((-?\d+),(-?\d+)\)--\((-?\d+),(-?\d+)\)',src)]
ref=re.findall(r'\\draw\[refvec.*',src)
print(names,len(att),len(ref)); print(ref[:3])
pts=[tuple(map(Fr,re.findall(r'-?\d+\.\d',l)))[:2] for l in ref]
V=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(pts,pts[1:]+pts[:1])]
ar=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(pts,pts[1:]+pts[:1]))/2
print('area',ar,'vectors',[(float(x),float(y)) for x,y in V])
H=Fr(1,2); f=lambda t:('%g'%float(t))
hf=lambda t:'%d'%(t//1)+(r'\half' if t%1 else '')
MX,MY=min(x for x,_ in cells),min(y for _,y in cells)
out=[]
for x,y in sorted(reg): out.append(r'\fill[region] (%d,%d) rectangle ++(1,1);'%(x-MX,y-MY))
for c in cells: out.append(r'\fill[%s,draw=%s,line width=.3pt] (%d,%d) rectangle ++(1,1);'%(cells[c],cells[c],c[0]-MX,c[1]-MY))
for w in sorted(map(sorted,walls)): out.append(r'\draw[outline] (%d,%d)--(%d,%d);'%(w[0][0]-MX,w[0][1]-MY,w[1][0]-MX,w[1][1]-MY))
own=[]
for p in pts:
    a,b=((p[0],p[1]-H),(p[0],p[1]+H)) if p[0].denominator==1 else ((p[0]-H,p[1]),(p[0]+H,p[1]))
    e=frozenset((tuple(map(int,a)),tuple(map(int,b))))
    out.append(r'\draw[attach] (%d,%d)--(%d,%d);'%(a[0]-MX,a[1]-MY,b[0]-MX,b[1]-MY)); own.append({comp[c] for c in cells if any(edge(c,d)==e for d in D4)})
for i,p in enumerate(pts):
    q=pts[(i+1)%12]; out.append(r'\draw[refvec] (%s,%s)--(%s,%s);'%(f(p[0]-MX),f(p[1]-MY),f(q[0]-MX),f(q[1]-MY)))
seq=[]
for i in range(12):
    c=own[i]&own[(i+1)%12]; assert len(c)==1; seq.append(names[c.pop()])
print('order',seq); assert sorted(seq)==sorted(names)
open('fig/fence.tex','w').write('\n'.join(out)+'\n')
W=[(x-y,x+y) for x,y in V]; pq=[tuple(sorted((abs(a),abs(b)))) for a,b in W]; print('pq',[(int(a),int(b)) for a,b in pq])
Q=[(x-y,x+y) for x,y in pts]; x0=min(a for a,_ in Q); y0=min(b for _,b in Q); Q=[(a-x0,b-y0) for a,b in Q]; LP=max(a for a,_ in Q); LQ=max(b for _,b in Q)
print('box',LP,LQ,'m',sum(a+b for a,b in pq)/2,'sum cut',LP*LQ-2*ar,'corner bound',float(7*sum(a for a,_ in pq)-sum(alpha(*t) for t in pq)-68))
o=[r'\draw[black!55] (0,0) rectangle (%s,%s);'%(f(LP),f(LQ))]
corn=[((LP,0),'arcE',lambda d:d[0]>0 and d[1]>0),((LP,LQ),'arcN',lambda d:d[0]<0 and d[1]>0),((0,LQ),'arcW',lambda d:d[0]<0 and d[1]<0),((0,0),'arcS',lambda d:d[0]>0 and d[1]<0)]
o2=[]
for (c,colr,t) in corn:
    I=[i for i in range(12) if t(W[i])]; s=next(i for i in I if (i-1)%12 not in I); ch=[Q[s]]; j=s
    while j in I: j=(j+1)%12; ch.append(Q[j])
    poly=ch+[c]; cut=abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(poly,poly[1:]+poly[:1])))/2; print(colr,'cut',cut,[tuple(map(int,pq[(s+z)%12])) for z in range(len(ch)-1)])
    o.append(r'\fill[%s!25] '%colr+'--'.join('(%s,%s)'%(f(a),f(b)) for a,b in poly)+'--cycle;')
    o2.append(r'\node[%s!80!black,font=\small] at (%g,%g) {$%s$};'%(colr,float(c[0]+(LP/2-c[0])*Fr(16,100)),float(c[1]+(LQ/2-c[1])*Fr(16,100)),hf(cut)))
for i in range(12):
    a,b=Q[i],Q[(i+1)%12]; d=(b[0]-a[0],b[1]-a[1]); colr=next((k[1] for k in corn if k[2](d)),'black!70')
    o.append(r'\draw[vec,%s] (%s,%s)--(%s,%s);'%(colr,f(a[0]),f(a[1]),f(b[0]),f(b[1])))
    nx,ny=-float(d[1]),float(d[0]); n=(nx*nx+ny*ny)**.5
    o.append(r'\node[font=\tiny] at (%.2f,%.2f) {$(%d,%d)$};'%(float(a[0]+b[0])/2+1.5*nx/n,float(a[1]+b[1])/2+1.0*ny/n,*pq[i]))
open('fig/box.tex','w').write('\n'.join(o+o2)+'\n')
o=[]; best={}
for P in P5:
    S=max(map(score,words(P))); cand=[z for z in words(P) if score(z)==S]
    cand.sort(key=lambda z:(-z['k'],z['D']<0,z['w'].count('L')+z['w'].count('R'),z['D']!=0)); best[name(P)]=(P,cand[0],S)
for idx,n in enumerate('ILNVWZYPUTFX'):
    P,z,S=best[n]; c,u=z['c'],z['u']; mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(c,c[1:])]
    h0=(2*u[0][0]-mv[0][0],2*u[0][1]-mv[0][1]); h1=(2*u[-1][0]-mv[-1][0],2*u[-1][1]-mv[-1][1])
    pt=[(c[0][0]+H-h0[0]*H,c[0][1]+H-h0[1]*H)]
    for a in u: pt.append((pt[-1][0]+a[0],pt[-1][1]+a[1]))
    X=max(x for x,_ in P)+1; Y=max(y for _,y in P)+1
    o.append(r'\begin{scope}[shift={(%g,%g)}]'%((idx%6)*5.6+2.5-X/2,-(idx//6)*7-Y/2))
    for x,y in P: o.append(r'\cell{%d}{%d}{%s}{}'%(x,y,'pA!55' if (x,y) in c else 'pB!55'))
    for p,h in ((pt[0],h0),(pt[-1],h1)):
        t=(-h[1]*H,h[0]*H); o.append(r'\draw[attach] (%s,%s)--(%s,%s);'%(f(p[0]-t[0]),f(p[1]-t[1]),f(p[0]+t[0]),f(p[1]+t[1])))
    o.append(r'\draw[line width=.9pt,black!65,densely dashed] '+'--'.join('(%s,%s)'%(f(a),f(b)) for a,b in pt)+';')
    o.append(r'\draw[refvec] (%s,%s)--(%s,%s);'%(f(pt[0][0]),f(pt[0][1]),f(pt[-1][0]),f(pt[-1][1])))
    o.append(r'\end{scope}\node[font=\small] at (%g,%g) {%s: $%s$};'%((idx%6)*5.6+2.5,-(idx//6)*7-3.2,n,hf(S)))
    print(n,z['w'],(int(z['p']),int(z['q'])),float(z['A']),z['D'],f(S))
open('fig/pieces.tex','w').write('\n'.join(o)+'\n')
