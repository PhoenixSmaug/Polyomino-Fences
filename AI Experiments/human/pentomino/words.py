"""options of the pentominoes as words: corridor of cells, headings h0..hk, turns L,S,R; checks Delta, D and lists the scores
s = 7q + alpha(p,q) + |e|, e = 2*Delta+5 - 9/4*D = A - 3/2*D + (r - l)"""
from fractions import Fraction as Fr
from opts import OPT,P5,name
from collections import defaultdict
H=Fr(1,2)
DIRS=[(1,0),(0,1),(-1,0),(0,-1)]
def eps(p,q): return 0 if p==0 else 1 if p==4 or p==q==2 else H if p%2 else 0
def alpha(p,q): return p+eps(p,q)-Fr(p*(q-p),2)
def paths(P):
    P=set(P); out=[]
    def rec(c):
        out.append(tuple(c)); x,y=c[-1]
        for dx,dy in DIRS:
            n=(x+dx,y+dy)
            if n in P and n not in c: rec(c+[n])
    for s in P: rec([s])
    best={}
    for c in out: best.setdefault((c[0],c[-1]),[]).append(c)
    return [c for v in best.values() for c in v if len(c)==min(map(len,v))]
def words(P):
    P=set(P)
    for c in paths(P):
        k=len(c); mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(c,c[1:])]
        for h0 in DIRS:
            if (c[0][0]-h0[0],c[0][1]-h0[1]) in P: continue
            for h1 in DIRS:
                if (c[-1][0]+h1[0],c[-1][1]+h1[1]) in P: continue
                h=[h0]+mv+[h1]
                if k==1 and h0==(-h1[0],-h1[1]): continue
                u=[((a[0]+b[0])*H,(a[1]+b[1])*H) for a,b in zip(h,h[1:])]
                t=[a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:])]
                A=sum(u[i][0]*u[j][1]-u[i][1]*u[j][0] for i in range(k) for j in range(i+1,k)); D=sum(t)
                x=abs(sum(a for a,_ in u)); y=abs(sum(b for _,b in u))
                # side of the other cells: flood from left of corridor
                left=set(); seen=set(c); st=[]
                for i,cc in enumerate(c):
                    for d in DIRS:
                        n=(cc[0]+d[0],cc[1]+d[1])
                        if n in P and n not in c and n not in left:
                            # d is left of the midline in cell i?
                            a=DIRS.index((-h[i][0],-h[i][1])); b=DIRS.index(h[i+1]); e=DIRS.index(d)
                            # left side: going clockwise from entry side a to exit side b
                            if (a-e)%4 < (a-b)%4 and e!=a: left.add(n); st.append(n)
                while st:
                    z=st.pop()
                    for d in DIRS:
                        n=(z[0]+d[0],z[1]+d[1])
                        if n in P and n not in c and n not in left: left.add(n); st.append(n)
                l=len(left); r=5-k-l
                yield dict(k=k,w=''.join({1:'L',0:'S',-1:'R'}[z] for z in t),mv=''.join('ENWS'[DIRS.index(m)] for m in mv),A=A,D=D,l=l,r=r,p=abs(x-y),q=x+y,a=max(x,y),u=u,c=c)
def score(o): return 7*o['q']+alpha(o['p'],o['q'])+abs(o['A']-Fr(3,2)*o['D']+o['r']-o['l'])
if __name__=='__main__':
    tot=0
    for P in P5:
        n=name(P); W=list(words(P)); M=max(max(x for x,_ in P),max(y for _,y in P))+1
        got=defaultdict(lambda:-99)
        for o in W:
            d=4*(o['A']+Fr(3,4)*o['D']+o['r']-o['l']-5); a=o['p']+o['q']; c=o['q']-o['p']
            kk=(int(a),int(c),o['D'],0); got[int(a),int(c),o['D']]=max(got[int(a),int(c),o['D']],d)
            assert o['a']<=M-Fr(o['D'],2),(n,o)
        ref=defaultdict(lambda:-99)
        for (a,c,D,B),d in OPT[n].items():
            if a: ref[a,c,D]=max(ref[a,c,D],d)
        assert dict(got)==dict(ref),n
        S=max(map(score,W)); tot+=S
        crude=set()
        for o in W:
            X=sum(abs(a) for a,_ in o['u']); Y=sum(abs(b) for _,b in o['u']); t=sum(z!='S' for z in o['w'])
            b=7*o['q']+alpha(o['p'],o['q'])+X*Y-Fr(t,4)+Fr(3,2)*abs(o['D'])+5-o['k']
            if b>S: crude.add((o['k'],int(o['q']),int(o['p']),o['w'],float(score(o)),float(b)))
        print(n,'M',M,'S',float(S),'max |e|',float(max(abs(o['A']-Fr(3,2)*o['D']+o['r']-o['l']) for o in W)),'need a look:',len(crude)); 
        for x in sorted(crude,reverse=True): print('    ',x)
    print('sum S',float(tot),'bound for 2|R|',float(tot-149))
