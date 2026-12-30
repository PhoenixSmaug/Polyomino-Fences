"""Checks the statements with numbers in hexomino-fence.tex, in exact arithmetic, from scratch. Options come from the boundary walk of
Definition 2 (opts.py) and, separately, from shortest paths (classes.py). Tables and figures are read from the TeX files. Stops at any mismatch."""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import re, random, math
from fractions import Fraction as Fr
from collections import defaultdict
from opts import grow, canon, options
from classes import shortest, rml, mono, D4
H=Fr(1,2); Q=Fr(1,4); tex=open('hexomino-fence.tex').read()
def ok(c,msg):
    if not c: raise SystemExit('FAILED: '+msg)
done=lambda m:print('ok  ',m,flush=True)
def num(z):
    z=z.strip().strip('$').strip(); s=-1 if z.startswith('-') else 1; z=z.lstrip('-'); v=Fr(0)
    m=re.search(r'\\frac(\d)(\d)$',z)
    if m: v+=Fr(int(m[1]),int(m[2])); z=z[:m.start()]
    if z.endswith(r'\half'): v+=H; z=z[:-5]
    return s*(v+(int(z) if z else 0))
P6=grow(6)
# ---------- pieces
ok(len(P6)==35,'35 pieces')
for P in P6:
    S=set(P); free={(x,y) for x in range(-1,8) for y in range(-1,8)}-S; st=[(-1,-1)]; seen={st[0]}
    while st:
        x,y=st.pop()
        for d in D4:
            n=(x+d[0],y+d[1])
            if n in free and n not in seen: seen.add(n); st.append(n)
    ok(seen==free,'no holes')
    for x,y in S:
        for d in (1,-1): ok(not((x+1,y+d) in S and (x+1,y) not in S and (x,y+d) not in S),'no touching vertex')
done('Lemma 7 (disc): 35 pieces')
# ---------- tables g, alpha
t=tex[tex.index('type & $(1,3)$'):tex.index(r'\label{tab:g}')]
ty=[tuple(map(int,z)) for z in re.findall(r'\((\d),(\d)\)',t.split(r'\\')[0])]
val=lambda k:[num(z) for z in next(r for r in t.split(r'\\') if k in r).split(k)[1].split('&')[1:]]
gv=val('$g$'); ra=val('ratio'); ok(len(ty)==len(gv)==len(ra)==10 and all(Fr(q,p)==r for (p,q),r in zip(ty,ra)),'ratios'); g=defaultdict(Fr,zip(ty,gv))
al=lambda p,q:7*p-g[p,q]
t=tex[tex.index(r'$\alpha(p,q)$ & $p=0$'):tex.index(r'\label{tab:alpha}')]; rows=[r for r in t.split(r'\\') if re.match(r'\s*(\\midrule)?\s*\$(q=)?\d\$ ',r)]
ok(len(rows)==6 and all([num(c) for c in r.split('&')[1:]]==[al(p,q) for p in range(q+1)] for q,r in enumerate(rows,1)),'alpha'); done('Tables 1, 2 (g, alpha)')
# ---------- corners
types=[(p,q) for q in range(1,7) for p in range(1,q+1)]; R=sorted({Fr(q,p) for p,q in types})
def area(E):
    y=0;C=Fr(0)
    for a,b in sorted(E,key=lambda v:Fr(v[1],v[0])): C+=Fr(a*b,2)+a*y; y+=b
    return C
def I2(T): return sum((b-a)*sum(p for p,q in T if Fr(q,p)>a)**2 for a,b in zip(R,R[1:]))/2     # 1/2 int_1^oo
random.seed(6); V=[(a,b) for a in range(1,7) for b in range(1,7)]
for _ in range(20000):
    E=[random.choice(V) for _ in range(random.randint(0,12))]; Z=sum(map(min,E)); C=area(E); T=[(min(v),max(v)) for v in E]
    ok(C==Fr(Z*Z,2)+I2([(b,a) for a,b in E if a>b])+I2([v for v in E if v[0]<v[1]]),'Lemma 5')
    s=sum(g[v] for v in T); ok(C>=(23+H)*Z+s-276-40 and C>=(24+H)*Z+s-300-40,'corner bound')
done('Lemma 5 and the linear corner bound on 20000 random corners')
# half lemma: exact dynamic programme over ALL multisets with F(1)<=SM; larger ones by g <= 15/2 p...: 1/2 int F^2 >= F(1)^2/2*(1/5) grows faster
SM=200; f={0:Fr(0)}
for j in range(len(R)-2,-1,-1):
    for (p,q) in types:
        if Fr(q,p)==R[j+1]:
            for S in range(p,SM+1):
                if S-p in f and f[S-p]+g[p,q]>f.get(S,-10**9): f[S]=f[S-p]+g[p,q]
    f={S:v-(R[j+1]-R[j])*S*S/2 for S,v in f.items()}
ok(max(f.values())==20,'Lemma 6')
ok(max(g[t]/t[0] for t in types)==8+H and all(Fr(S*S,10)>(8+H)*S for S in range(SM+1,SM+3)) ,'large F(1)')   # F>=F(1) on [1,6/5); S>85 suffices
i=tex.index(r'\varphi&-16&'); L=tex[i:tex.index(r'\end{array}',i)].split(r'\\')
ph=[num(z) for z in L[0].split('&')[1:]]; ps=[num(z) for z in re.sub(r'^\[.*?\]','',L[1].strip()).split('&')[1:]]
PH=lambda U:Fr(U*U,3)-5*U+min(4*e*e+2*e*U-16*e for e in range(9)); PS=lambda T:Fr(T*T,6)-T-(H if T%2 else 0)
ok(ph==[PH(U) for U in range(11)] and ps==[PS(T) for T in range(11)],'phi, psi table')
ok([min(4*e*e+2*e*U-16*e for e in range(9)) for U in range(7)]==[-16,-12,-8,-6,-4,-2,0],'min over e'); ok(all(PH(U+1)>=PH(U) and PS(U+1)>=PS(U) for U in range(10,300)),'increasing')
ok(min(PH(U)+PS(T) for U in range(80) for T in range(80) if (U-T)%3==0)==-20,'phi+psi>=-20')
for c in range(6):
  for h in range(4):
    for n in range(4):
      for ff in range(4):
        for a in range(4):
          for e in range(4):
            T=c+2*h+2*n+3*ff; U=T+3*a
            X=Q*(U+4*e)**2+Fr(U*U,12)+Fr(T*T,6)+Q*(c+2*h)**2+Q*c*c-(7*c+13*h+12*n+17*ff+15*a+16*e)
            ok(X>=PH(U)+PS(T) and X>=-20,'X')
            ok(I2([(1,3)]*c+[(2,5)]*h+[(2,4)]*n+[(3,6)]*ff+[(3,5)]*a+[(4,6)]*e)==X+7*c+13*h+12*n+17*ff+15*a+16*e,'integral')
done('Lemma 6: maximum of sum g - 1/2 int F^2 is exactly 20 (all multisets), phi/psi table, every step of the proof on a grid')
# ---------- box identity and sorting lemma
area2=lambda V:sum(V[i][0]*V[j][1]-V[i][1]*V[j][0] for i in range(len(V)) for j in range(i+1,len(V)))
for _ in range(3000):
    W=[(Fr(random.randint(-8,8),2),Fr(random.randint(-8,8),2)) for _ in range(random.randint(2,9))]; W.append((-sum(x for x,_ in W),-sum(y for _,y in W))); W=[v for v in W if v!=(0,0)]
    K=sorted(W,key=lambda v:math.atan2(v[1],v[0])); A=area2(K); ok(area2(W)<=A,'sorting'); E=[(x-y,x+y) for x,y in K]; LP=sum(abs(a) for a,_ in E)/2; LQ=sum(abs(b) for _,b in E)/2; C=0
    for sx,sy in((1,1),(-1,1),(-1,-1),(1,-1)): C+=area([(abs(a),abs(b)) if sx*sy>0 else (abs(b),abs(a)) for a,b in E if a*sx>0 and b*sy>0])
    ok(A==LP*LQ-C and LP+LQ==sum(max(abs(x),abs(y)) for x,y in W),'box')
done('equations (1), (2) and Lemma 4 on 3000 random polygons')
# ---------- options: paths against the boundary walk; Lemmas 8-10, 12, 13
def words(P):
    S=set(P)
    for c in shortest(P):
        mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(c,c[1:])]; k=len(c)
        for h0 in D4:
            if (c[0][0]-h0[0],c[0][1]-h0[1]) in S: continue
            for h1 in D4:
                if (c[-1][0]+h1[0],c[-1][1]+h1[1]) in S or (k==1 and h0==(-h1[0],-h1[1])): continue
                h=[h0]+mv+[h1]; u=[((a[0]+b[0])*H,(a[1]+b[1])*H) for a,b in zip(h,h[1:])]; t=[a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:])]
                A=sum(u[i][0]*u[j][1]-u[i][1]*u[j][0] for i in range(k) for j in range(i+1,k)); D=sum(t); x=abs(sum(a for a,_ in u)); y=abs(sum(b for _,b in u))
                wt=[H]+[1]*(k-1)+[H]; ok(A==sum(wt[i]*wt[j]*(h[i][0]*h[j][1]-h[i][1]*h[j][0]) for i in range(k+1) for j in range(i+1,k+1))-Q*D,'How to compute A')
                yield k,mv,h,t,A,D,int(abs(x-y)),int(x+y),rml(P,c,h0,h1),u
Mx=lambda P:max(max(x for x,_ in P),max(y for _,y in P))+1
base=[0,5,4+3*Q,5,5+3*Q,7,8+3*Q]; best={}; opt={}; cnt=0; am=[Fr(k*k-1,4) for k in range(7)]
ok(all(am[k]+6-k==base[k] for k in range(1,7)),'rough numbers')
for P in P6:
    M=Mx(P); ref=defaultdict(lambda:Fr(-99)); got=defaultdict(lambda:Fr(-99)); s1=s2=Fr(6)
    for (a,c,D,B),d in options(P).items():
        if a or c: k=((a-c)//2,(a+c)//2,D); ref[k]=max(ref[k],Fr(d,8))
    for (p,q,D),De in ref.items():      # best scores from the boundary walk; e<0 occurs with the reversed option of the mirror image
        e=2*De+6-Fr(11,4)*D; s=(30+H)*q+al(p,q)+e; s1=max(s1,s)
        ok(Fr(p+q,2)<=M-Fr(D,2),'Lemma 10')
        if Fr(p+q,2)==M-Fr(D,2): s2=max(s2,s-p)
    best[P]=(M,s1,s2); opt[P]=ref; five=False
    for k,mv,h,t,A,D,p,q,rl,u in words(P):
        cnt+=1; De=(A+Fr(3,4)*D+rl-6)/2; got[p,q,D]=max(got[p,q,D],De); e=A-2*D+rl; s=(30+H)*q+al(p,q)+abs(e); full=Fr(p+q,2)==M-Fr(D,2)
        ok(e==2*De+6-Fr(11,4)*D and 2*De<6,'(10)'); ok(s<=s1 and (not full or s-p<=s2),'|e|')
        X=sum(abs(x) for x,_ in u); Y=sum(abs(y) for _,y in u); w={d:sum((H if i in(0,k) else 1) for i,z in enumerate(h) if z==d) for d in D4}
        ok(X==w[1,0]+w[-1,0] and Y==w[0,1]+w[0,-1] and abs(A)<=X*Y and abs(A)<=am[k],'9a'); ok(k-q==2*min(w[1,0],w[-1,0])+2*min(w[0,1],w[0,-1]),'(11)')
        ok(all(t[i]*t[i+1]!=1 for i in range(1,k-2)) and abs(D)<=4,'9b'); ok((D-p-q)%2==0,'9c')
        ok((D!=0 or (k-q)%2==0) and (abs(D)!=2 or (k-q)%2==1) and (abs(D)!=3 or k-q>=2) and (abs(D)!=4 or k-q>=4),'9d')
        ok(abs(e)<=base[k]+2*abs(D),'rough |e|')
        mono_=len(set(mv))<=2 and not any((-x,-y) in mv for x,y in mv)
        if k-q<=1: ok(mono_,'monotone')
        if q==k:
            a,b=sorted((sum(x!=0 for x,_ in mv),sum(y!=0 for _,y in mv)),reverse=True); A0=sum(x[0]*y[1]-x[1]*y[0] for i,x in enumerate(mv) for y in mv[i+1:]); J=abs(A0+rl)
            ok(abs(A0)<=a*b and (p in (abs(a+1-b),abs(a-1-b)) if D==0 else abs(D)==1 and p==a-b),'Lemma 12 p')
            ok(abs(e)==J if D==0 or k==5 else k not in (4,6) or abs(e)<=J+H,'Lemma 12 e'); ok(abs(A-2*D)==abs(A0) if D==0 else abs(A-2*D-A0)==abs(Fr(k-5,2)),'Lemma 12 A')
        if q<=3: ok(s<=125+Q,'13a')
        if q==4: ok(s<=122+al(p,4)+14+3*Q and (p>2 or s<=138+3*Q),'13b')
        if q==4 and p==4: ok((k==4 and len(set(mv))==1 and s==150+abs(rl)) or (k==5 and len(set(mv))==1 and s<=161) or (k==6 and s<=158),'13c')
        if q==5 and k==6: ok(s<=152+H+al(p,5)+12+3*Q,'13d')
    ok(dict(got)==dict(ref),'options of the paths = options of the boundary walk')
done('Lemmas 8, 9, 10, 12, 13 on all %d path options; maximal Delta of every (p,q,D) agrees with the boundary walk'%cnt)
# ---------- Table 3 and Figure 4
fig=open('fig/pieces.tex').read(); no={}
for m in re.finditer(r'\\begin\{scope\}(.*?)\\end\{scope\}\\node.*?\{(\d+)\};',fig,re.S):
    c={tuple(map(int,z[:2])):z[2] for z in re.findall(r'\\cell\{(\d)\}\{(\d)\}\{(p\w)',m[1])}; no[int(m[2])]=(c,re.search(r'midline\] (.*?);',m[1])[1])
ok(sorted(no)==list(range(1,36)) and sorted(canon(tuple(c)) for c,_ in no.values())==P6,'Figure 4: all 35 pieces')
T={}; tot=[0,0,0,0]
for r in open('tab-scores.tex'):
    r=re.sub(r'\\\\(\[.*?\])?\s*$','',r).split('&'); z=[int(x) for x in re.findall(r'\d+',r[0])]; z=list(range(z[0],z[-1]+1)) if '--' in r[0] else z; ok(len(z)==int(r[1]),'number')
    for i in z: ok(i not in T,'twice'); T[i]=(int(num(r[2])),tuple(map(int,re.findall(r'\d',r[3]))),*map(num,r[4:]))
ok(sorted(T)==list(range(1,36)),'Table 3 rows')
for i,(k,ab,J,M,s,s_) in T.items():
    cells,path=no[i]; P=canon(tuple(cells)); ok(best[P]==(M,s,s_),'Table 3: M, s, s\' of piece %d'%i)
    m={z:mono(P,z) for z in (4,5,6)}; km=max(z for z in m if m[z]); kmax=max(map(len,shortest(P))); ok(k==km,'class')
    ok(all(len(js)==1 for *_,js,_ in m[k]),'J independent of the ends'); js={}
    for z in (4,5,6):
        for a,_,j,c in m[z]: js[z,a]=max((js.get((z,a),0),)+j)
    ok(js[k,ab]==J,'J of piece %d'%i)
    pt=[(int(float(x)-.5),int(float(y)-.5)) for x,y in re.findall(r'\(([\d.]+),([\d.]+)\)',path)]; ok(len(pt)==k and set(pt)=={z for z,c in cells.items() if c=='pA'},'drawn path')
    mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(pt,pt[1:])]; ok(all(abs(x)+abs(y)==1 for x,y in mv) and tuple(sorted((sum(x!=0 for x,_ in mv),sum(y!=0 for _,y in mv)),reverse=True))==ab,'drawn path (a,b)')
    A0=sum(x[0]*y[1]-x[1]*y[0] for a,x in enumerate(mv) for y in mv[a+1:]); ok(abs(A0+rml(tuple(cells),pt,mv[0],mv[-1]))==J,'drawn path J')
    row5=any(z==5 and a==(4,0) for z,a in js); ok(row5==(i in (1,2,11,12)),'five in a row')
    if i<=10: ok(len(m[6])==2,'one path')
    if 13<=i<=23: ok((5,(3,1)) in js and M==4,'13-23')
    if i==24: ok(set(z for z in js if z[0]>=5)=={(5,(2,2))} and kmax==5 and all(len(c)<5 or tuple(c) in {x[3] for x in m[5]} for c in shortest(P)),'24')
    if 25<=i<=28: ok(M==3 and set(z for z in js if z[0]>=5)=={(5,(2,2))},'25-28')
    if i>=29: ok(kmax<=5 and set(a for z,a in js if z==4)==({(2,1)} if i>31 else {(2,1),(3,0)}) and (i<32)==(M==4),'29-35')
    for j,v in enumerate((1,M,s,s_)): tot[j]+=v
ok(tot==[35,139,5802,5699+H],'sums'); ok(r'$139$ & $5802$ & $5699\half$' in tex,'sums in the text')
done('Lemma 11, Table 3, Figure 4: classes, J, M, s_max, s\'_max are the exact maxima; sums 139, 5802, 5699 1/2')
# ---------- the end
ok(all(Fr(m*m-m%2,4)-61*m<=-3672 for m in range(108,137)) and Fr(137**2-1,4)-61*137==-3665,'brackets')
ok(-3672+1264-199+5802==3195 and -3665+1360-199+tot[3]==3195+H and 107**2//4+210==3072,'totals'); done('Section 7: 3072, 3195, 3195 1/2, all below 3196')
# ---------- independent of the tables: all selections by dynamic programming over (2m, sum D) with the true options, both corner bounds
import numpy as np      # only integer arithmetic: values times 8
def dp(z):
    DM=4*35; NEG=-10**12; st=np.full((420,2*DM+1),NEG,dtype=np.int64); st[0,DM]=0     # index 2m, sum D + DM; no truncation, |D|<=4
    for P in P6:
        O={(0,0):0}
        for (p,q,D),De in opt[P].items():
            v=8*(2*De-z*p-g[p,q]); ok(v.denominator==1,'eighths'); O[p+q,D]=max(O.get((p+q,D),NEG),int(v))
        ns=np.full_like(st,NEG)
        for (m,d),w in O.items():
            lo,hi=max(0,-d),min(2*DM+1,2*DM+1-d); src=st[:420-m,lo:hi]; np.maximum(ns[m:,lo+d:hi+d],np.where(src>NEG//2,src+w,NEG),out=ns[m:,lo+d:hi+d])
        st=ns
    return {k//2:Fr(int(st[k,DM+4]),8) for k in range(0,420,2) if st[k,DM+4]>NEG//2}
a,b=dp(23+H),dp(24+H); ok(max(a)==137,'largest m'); up={m:m*m//4+min(a[m]+1264,b[m]+1360) for m in a }
ok(max(up.values())<3196 and up[137]==b[137]+4692+1360,'DP'); done('ALL selections of 35 options with sum D = 4: largest m is 137; bounds for 2|R|: m=137: %s, m=136: %s, largest %s'%(up[137],up[136],max(up.values())))
# ---------- the fence of Figure 1
f=open('fig/fence.tex').read(); reg=set(); I=lambda z:tuple(map(int,z))
for z in re.findall(r'\[region\] \((\d+),(\d+)\) rectangle \((\d+),(\d+)\)',f):
    a,b_,c,d=I(z); new={(x,y) for x in range(a,c) for y in range(b_,d)}; ok(not new&reg,'overlap'); reg|=new
pc=[I(z) for z in re.findall(r'\\fill\[p\w,.*?\] \((\d+),(\d+)\)',f)]; wl={(I(z[:2]),I(z[2:])) for z in re.findall(r'outline\] \((\d+),(\d+)\)--\((\d+),(\d+)\)',f)}; C=set(pc)
ok(len(pc)==len(C)==210 and not reg&C and len(reg)==1597,'210 fence cells, 1597 region cells')
def comp(S,nb):
    S=set(S); out=[]
    while S:
        st=[S.pop()]; c=set(st)
        while st:
            for n in nb(st.pop()):
                if n in S: S.remove(n); c.add(n); st.append(n)
        out.append(c)
    return out
n4=lambda z:[(z[0]+x,z[1]+y) for x,y in D4]; n8=lambda z:[(z[0]+i,z[1]+j) for i in(-1,0,1) for j in(-1,0,1)]
def wall(a,b):
    if a[0]!=b[0]: x=max(a[0],b[0]); return ((x,a[1]),(x,a[1]+1))
    y=max(a[1],b[1]); return ((a[0],y),(a[0]+1,y))
pcs=comp(C,lambda z:[n for n in n4(z) if wall(z,n) not in wl]); ok(sorted(canon(tuple(p)) for p in pcs)==P6,'each piece once'); ok(len(comp(C,n4))==1,'connected')
fr=[(x,y) for x in range(-2,52) for y in range(-2,52) if (x,y) not in C]; ok(reg in comp(fr,n8),'region is a component')
rows=[sum(y==j for _,y in reg) for j in sorted({y for _,y in reg},reverse=True)]; ok(r',\allowbreak '.join(map(str,rows)) in tex,'row counts')
done('Figure 1: a fence with 35 different hexominoes, region with 1597 cells, row counts')
print('ALL CHECKS PASSED')
