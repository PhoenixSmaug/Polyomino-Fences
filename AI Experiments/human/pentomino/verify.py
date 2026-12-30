"""Checks every statement with numbers in pentomino-fence.tex, in exact arithmetic. The options come from the boundary walk
(Definition 2, computed separately in opts.py), not from the paths used in the text. Any mismatch stops the program."""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import re, random, itertools
from fractions import Fraction as Fr
from collections import defaultdict
from opts import P5, OPT, name, options, canon
H=Fr(1,2); tex=open('pentomino-fence.tex').read()
def ok(c,msg):
    if not c: raise SystemExit('FAILED: '+msg)
done=lambda m:print('ok  ',m,flush=True)
num=lambda z:(lambda z:(-1 if z.startswith('-') else 1)*(Fr(re.sub(r'\D','',z.replace(r'\half','')) or 0)+(H if r'\half' in z else 0)))(z.strip().strip('$'))
eps=lambda p,q:Fr(0) if p==0 or (p==2 and q>2) else H if p%2 else Fr(1)
al=lambda p,q:p+eps(p,q)-Fr(p*(q-p),2)
# ---------- pieces
ok(len(P5)==12 and sorted(map(name,P5))==sorted('FILNPTUVWXYZ'),'twelve pieces')
for P in P5:
    S=set(P); X=[x for x,_ in P]; Y=[y for _,y in P]
    free={(x,y) for x in range(min(X)-1,max(X)+2) for y in range(min(Y)-1,max(Y)+2)}-S
    st=[min(free)]; seen={st[0]}
    while st:
        x,y=st.pop()
        for n in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if n in free and n not in seen: seen.add(n); st.append(n)
    ok(seen==free,'no holes')
    for x,y in S:
        for d in (1,-1): ok(not((x+1,y+d) in S and (x+1,y) not in S and (x,y+d) not in S),'no touching vertex')
done('Lemma 6 (disc)')
# ---------- table alpha
t=tex[tex.index(r'$\alpha(p,q)$ & $p=0$'):tex.index(r'\label{tab:alpha}')]
rows=[r for r in t.split(r'\\') if re.match(r'\s*(\\midrule)?\s*\$(q=)?\d\$ ',r)]; ok(len(rows)==5,'alpha rows')
for q,r in enumerate(rows,1): ok([num(c) for c in r.split('&')[1:]]==[al(p,q) for p in range(q+1)],'alpha row %d'%q)
done('Table 1 (alpha)')
# ---------- corner lemma: all corners with Z<=11 (vectors in order of slope; both orientations), exact area from the picture
types=[(p,q) for q in range(1,6) for p in range(1,q+1)]; vec=sorted({(a,b) for p,q in types for a,b in((p,q),(q,p))},key=lambda v:Fr(v[1],v[0])); cnt=eq=0
def corner(i,x,y,C,Z,rhs):
    global cnt,eq
    lhs=Fr(C,2); ok(lhs>=6*Z-17+rhs,'corner lemma'); cnt+=1; eq+=lhs==6*Z-17+rhs
    for j in range(i,len(vec)):
        a,b=vec[j]; p,q=min(a,b),max(a,b)
        if Z+p<=11: corner(j,x+a,y+b,C+a*b+2*a*y,Z+p,rhs+Fr(p*(q-p),2)-eps(p,q))
corner(0,0,0,0,0,Fr(0))
for Z in range(12,200): ok(H*(Z-6)**2>=1,'large Z')
done('Lemma 5 (corner): %d corners with Z<=11, %d equalities; larger Z by the square'%(cnt,eq))
# ---------- box identity (1),(2) and sorting lemma on random closed polygons
random.seed(5)
area2=lambda V:sum(V[i][0]*V[j][1]-V[i][1]*V[j][0] for i in range(len(V)) for j in range(i+1,len(V)))
import math
for _ in range(3000):
    V=[(Fr(random.randint(-8,8),2),Fr(random.randint(-8,8),2)) for _ in range(random.randint(2,9))]; V.append((-sum(x for x,_ in V),-sum(y for _,y in V))); V=[v for v in V if v!=(0,0)]
    K=sorted(V,key=lambda v:math.atan2(v[1],v[0])); A=area2(K)   # = 2 area(K)
    ok(area2(V)<=A,'sorting'); W=[(x-y,x+y) for x,y in K]; LP=sum(abs(a) for a,_ in W)/2; LQ=sum(abs(b) for _,b in W)/2; C=0
    for sx,sy in((1,1),(-1,1),(-1,-1),(1,-1)):
        E=[(a,b) if sx*sy>0 else (b,a) for a,b in W if a*sx>0 and b*sy>0]; E=sorted(((abs(a),abs(b)) for a,b in E),key=lambda v:Fr(v[1])/v[0]); y=0
        for a,b in E: C+=a*b*H+a*y; y+=b
    ok(A==LP*LQ-C,'box identity'); ok(LP+LQ==sum(max(abs(x),abs(y)) for x,y in V),'m')
done('equations (1)-(3) and Lemma 4 on 3000 random polygons')
# ---------- paths against the boundary walk
from words import words
best={}; allw={}; a_k={1:Fr(0),2:Fr(3,4),3:Fr(2),4:Fr(15,4),5:Fr(6)}
for P in P5:
    n=name(P); W=list(words(P)); allw[n]=W; got=defaultdict(lambda:-99); ref=defaultdict(lambda:-99); Mx=max(max(x for x,_ in P),max(y for _,y in P))+1
    for (a,c,D,B),d in OPT[n].items():
        if a: ref[(a-c)//2,(a+c)//2,D]=max(ref[(a-c)//2,(a+c)//2,D],Fr(d,8))
    for o in W:
        p,q,D,k,A,l,r=int(o['p']),int(o['q']),o['D'],o['k'],o['A'],o['l'],o['r']; De=(A+Fr(3,4)*D+r-l-5)/2; got[p,q,D]=max(got[p,q,D],De)
        e=A-Fr(3,2)*D+r-l; s=7*q+al(p,q)+abs(e); o['s']=s; o['e']=e
        ok(e==2*De+5-Fr(9,4)*D,'(9)'); ok(2*De<=4,'2 Delta <= 4')
        X=sum(abs(x) for x,_ in o['u']); Y=sum(abs(y) for _,y in o['u']); tau=sum(z!='S' for z in o['w'])
        ok(abs(A)<=X*Y-Fr(tau,4) and abs(A)<=a_k[k],'9a'); ok((D-p-q)%2==0 and (D%2==0 or p<q),'9b')
        ok(k>=q and (D!=0 or (k-q)%2==0) and (abs(D)!=2 or (k-q)%2==1) and (abs(D)!=3 or k-q>=2) and (abs(D)!=4 or (k==5 and q<=1)) and abs(D)<=4,'9c')
        if abs(D)==2 and k-q==1 and k>=4: ok(abs(e-(r-l))<=3,'9d')
        lim=(24 if k<=3 else Fr(55,2)) if q<=2 else (Fr(57,2) if k<=4 else Fr(65,2)) if q==3 else 34 if q==4 and k==4 else (Fr(71,2) if p<=2 else Fr(75,2)) if q==4 else 999
        ok(s<=lim,'Lemma 10'); ok(o['a']<=Mx-Fr(D,2),'Lemma 11')
        if n=='N' and q==4 and k==5: ok(s<=36,'N')
        if n in 'YPTF': ok(k<=4,'k<=4')
        if n=='X': ok(k<=3,'k<=3')
        if n=='Z': ok(not(q==4 and p>=3),'Z')
    ok(dict(got)==dict(ref),'options of '+n); best[n]=(max(Fr(5),max(o['s'] for o in W)),Mx)
done('Lemmas 7, 9, 10, 11: all options of all pieces; the maximal Delta of every (p,q,D) agrees with the boundary walk')
r=re.search(r'piece & (.*?)& sum.*?\$s_\{\\max\}\$ &(.*?)\\\\\s*\$M\$ &(.*?)\\\\',tex,re.S); L=[z.strip() for z in r[1].strip(' &').split('&')]; S=[num(z) for z in r[2].split('&')]; M=[num(z) for z in r[3].split('&')]
ok(len(L)==12 and S[:12]==[best[n][0] for n in L] and M[:12]==[best[n][1] for n in L] and sum(S[:12])==S[12]==Fr(813,2) and sum(M[:12])==M[12]==41,'Table 2')
done('Lemma 8 and Table 2')
# ---------- word tables
AR={r'\rightarrow':(1,0),r'\uparrow':(0,1),r'\leftarrow':(-1,0),r'\downarrow':(0,-1)}
def head(c): return [AR[z] for z in re.findall(r'\\(?:right|up|left|down)arrow',c)]
def calc(h):
    k=len(h)-1; w=[H]+[1]*(k-1)+[H]; det=lambda a,b:a[0]*b[1]-a[1]*b[0]; D=sum(det(a,b) for a,b in zip(h,h[1:]))
    A=sum(w[i]*w[j]*det(h[i],h[j]) for i in range(k+1) for j in range(i+1,k+1))-Fr(D,4)   # the rule 'How to compute A'
    x=abs(sum(a*b[0] for a,b in zip(w,h))); y=abs(sum(a*b[1] for a,b in zip(w,h)))
    return (abs(x-y),x+y),A,D,''.join({1:'L',0:'S',-1:'R'}[det(a,b)] for a,b in zip(h,h[1:]))
mir=lambda w:w.translate(str.maketrans('LR','RL')); cl=lambda w:min(w,mir(w),w[::-1],mir(w[::-1]))
def lines(f): return [re.sub(r'\\\\(\[.*?\])?\s*$','',l).split('&') for l in open(f)]
pq=lambda c:tuple(map(int,re.findall(r'\d',c)))
seen=defaultdict(set); cur={}
for l in lines('tab-five.tex'):
    ok(len(l)==17,'row')
    for side,c in ((0,l[:8]),(1,l[9:])):
        if c[0].strip(): cur[side]=c[0].strip()
        n=cur[side]; h=head(c[1]); (v,A,D,w)=calc(h); ok(len(h)==6 and v==pq(c[2]) and v[1]==5,'five types'); e=A-Fr(3,2)*D; s=35+al(*v)+abs(e)
        ok([num(z) for z in c[3:]]==[al(*v),A,D,e,s],'Table 3 '+n+w)
        ok(any(cl(o['w'])==cl(w) and o['s']==s for o in allw[n] if o['q']==5),'Table 3 occurs'); seen[n].add(cl(w))
for n in 'ILNVWZ': ok(seen[n]=={cl(o['w']) for o in allw[n] if o['q']==5},'Table 3 complete '+n)
four={}
for l in lines('tab-four.tex'):
    ok(len(l)==15,'row4')
    for c,val in ((l[:7],2),(l[8:],0)):
        h=head(c[0]); v,A,D,w=calc(h); ok(w in c[1] and v==pq(c[2]) and [num(z) for z in c[3:]]==[al(*v),A,D,A-Fr(3,2)*D] and A-Fr(3,2)*D==val and al(*v)==0 and v[1]==4,'Table 4'); four[cl(w)]=val
for n,mx in (('P',{2:29,0:29}),('U',{2:29}),('T',{2:31}),('F',{2:31,0:29})):
    O=[o for o in allw[n] if o['q']==4]; ok(all(o['k']==4 and cl(o['w']) in four and o['s']==mx[four[cl(o['w'])]] for o in O),'q=4 '+n); ok({four[cl(o['w'])] for o in O}==set(mx),'q=4 all '+n)
n=''; sx=defaultdict(set)
for c in lines('tab-three.tex'):
    if c[0].strip(): n=c[0].strip()
    h=head(c[1]); v,A,D,w=calc(h); rl=num(c[7]); e=A-Fr(3,2)*D+rl; s=21+al(*v)+abs(e)
    ok(w in c[2] and v==pq(c[3]) and v[1]==3 and [num(z) for z in c[4:]]==[al(*v),A,D,rl,e,s],'Table 5'); ok(any(cl(o['w'])==cl(w) and o['s']==s for o in allw[n]),'Table 5 occurs'); sx[n].add(cl(w))
ok(sx['X']=={cl(o['w']) for o in allw['X'] if o['q']==3},'X complete'); ok(sx['U']=={cl(o['w']) for o in allw['U'] if o['q']==3 and o['k']==5},'U complete')
done('Tables 3, 4, 5: every entry, and complete against all options')
# ---------- the end: arithmetic of the text
for m in range(17,40):
    b=Fr(m*m-m%2,4)-14*m+68; ok(b<=-98,'bracket')
ok(-98+Fr(813,2)-60+9==Fr(515,2),'257.5'); done('Section 7: bracket <= -98 for 17<=m<=39, total 257 1/2')
# ---------- independent of Lemmas 8, 10, 11: all selections by dynamic programming over (2m, sum D), with the true options
st={(0,0):Fr(0)}
for P in P5:
    n=name(P); O={}
    for (a,c,D,B),d in OPT[n].items():
        k=(a,D); val=7*((a+c)//2)+al((a-c)//2,(a+c)//2)+Fr(d,4); O[k]=max(O.get(k,-999),val)
    ns={}
    for (m,D),v in st.items():
        for (a,d),w in O.items():
            z=(m+a,D+d)
            if v+w>ns.get(z,-999): ns[z]=v+w
    st=ns
res={}
for (m2,D),v in st.items():
    if D==4 and m2%2==0:
        m=m2//2; res[m]=v+Fr(m*m-m%2,4)-14*m+68
ok(max(res)==39,'largest m'); top=max(v for m,v in res.items() if m>=17); ok(top==Fr(515,2),'DP maximum'); ok(all(v<258 for m,v in res.items() if m>=17),'DP')
done('all 12-fold selections with sum D = 4: largest m is 39, largest value of the bound (m>=17) is %s'%top)
# ---------- the fence with 128 cells, from the figure of the text
f=open('fig/fence.tex').read(); reg={tuple(map(int,z)) for z in re.findall(r'\[region\] \((-?\d+),(-?\d+)\)',f)}; pc=[tuple(map(int,z)) for z in re.findall(r'\\fill\[p\w,.*?\] \((-?\d+),(-?\d+)\)',f)]
wl={((int(a),int(b)),(int(c),int(d))) for a,b,c,d in re.findall(r'outline\] \((-?\d+),(-?\d+)\)--\((-?\d+),(-?\d+)\)',f)}
ok(len(pc)==len(set(pc))==60 and not reg&set(pc),'60 cells'); C=set(pc)
def comp(S,nb):
    S=set(S); out=[]
    while S:
        st=[S.pop()]; c=set(st)
        while st:
            for n in nb(st.pop()):
                if n in S: S.remove(n); c.add(n); st.append(n)
        out.append(c)
    return out
n4=lambda z:[(z[0]+1,z[1]),(z[0]-1,z[1]),(z[0],z[1]+1),(z[0],z[1]-1)]
def wall(a,b):
    if a[0]!=b[0]: x=max(a[0],b[0]); return ((x,a[1]),(x,a[1]+1))
    y=max(a[1],b[1]); return ((a[0],y),(a[0]+1,y))
pcs=comp(C,lambda z:[n for n in n4(z) if wall(z,n) not in wl])
ok(sorted(name(canon(tuple(p))) for p in pcs)==sorted('FILNPTUVWXYZ'),'pieces of the fence'); ok(len(comp(C,n4))==1,'fence connected')
n8=lambda z:[(z[0]+i,z[1]+j) for i in(-1,0,1) for j in(-1,0,1)]
free=[(x,y) for x in range(-3,25) for y in range(-3,25) if (x,y) not in C]; ok(reg in comp(free,n8) and len(reg)==128,'region 128')
rows=[sum(y==j for _,y in reg) for j in sorted({y for _,y in reg},reverse=True)]; ok(','.join(map(str,rows)) in tex,'row counts'); done('Figure 1: a fence, region with 128 cells, row counts')
print('ALL CHECKS PASSED')
