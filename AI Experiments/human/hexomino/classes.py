"""classes of the 35 hexominoes by monotone shortest paths: (moves a,b with a>=b, A0, r-l); independent path code"""
from fractions import Fraction as Fr
from opts import grow, canon
D4=[(1,0),(0,1),(-1,0),(0,-1)]
def dist(P,s):
    d={s:0}; q=[s]
    for z in q:
        for e in D4:
            n=(z[0]+e[0],z[1]+e[1])
            if n in P and n not in d: d[n]=d[z]+1; q.append(n)
    return d
def shortest(P):
    P=set(P); out=[]
    for s in sorted(P):
        d=dist(P,s)
        def rec(c):
            if len(c)>0: out.append(tuple(c))
            for e in D4:
                n=(c[-1][0]+e[0],c[-1][1]+e[1])
                if n in P and d[n]==len(c): rec(c+[n])
        rec([s])
    return out
def rml(P,c,h0,h1):
    """r-l: number of cells right minus left of the path; sides found by flood from the cells at the path"""
    P=set(P); mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(c,c[1:])]; h=[h0]+mv+[h1]; side={}
    for i,z in enumerate(c):
        a=D4.index((-h[i][0],-h[i][1])); b=D4.index(h[i+1])
        for e in D4:
            n=(z[0]+e[0],z[1]+e[1]); j=D4.index(e)
            if n in P and n not in c: side[n]=1 if (a-j)%4<(a-b)%4 else -1     # clockwise from entry side to exit side = left
    st=list(side)
    while st:
        z=st.pop()
        for e in D4:
            n=(z[0]+e[0],z[1]+e[1])
            if n in P and n not in c:
                if n in side: assert side[n]==side[z]
                else: side[n]=side[z]; st.append(n)
    assert len(side)==len(P)-len(c); return -sum(side.values())
def A0(mv): return sum(a[0]*b[1]-a[1]*b[0] for i,a in enumerate(mv) for b in mv[i+1:])
def mono(P,k):
    """monotone shortest paths with k cells: (a,b,|A0+r-l| set over ends)"""
    out=[]
    for c in shortest(P):
        if len(c)!=k: continue
        mv=[(b[0]-a[0],b[1]-a[1]) for a,b in zip(c,c[1:])]; S=set(mv)
        if any((-x,-y) in S for x,y in S): continue
        n=sorted((sum(x!=0 for x,_ in mv),sum(y!=0 for _,y in mv)),reverse=True); r=set()
        dirs=S if len(S)==2 else S|{(y,x) for x,y in S}|{(-y,-x) for x,y in S}
        for h0 in dirs:
            for h1 in dirs:
                if (c[0][0]-h0[0],c[0][1]-h0[1]) in P or (c[-1][0]+h1[0],c[-1][1]+h1[1]) in P: continue
                if h0==(-h1[0],-h1[1]): continue
                r.add(abs(A0(mv)+rml(P,c,h0,h1)))
        out.append((tuple(n),abs(A0(mv)),tuple(sorted(r)),c))
    return out
if __name__=='__main__':
    for i,P in enumerate(grow(6)):
        kmax=max(map(len,shortest(P)))
        for k in (6,5,4):
            m=mono(P,k)
            if m: break
        print(i,'M',max(max(x for x,_ in P),max(y for _,y in P))+1,'kmax',kmax,'k',k,sorted({(a,b,c) for a,b,c,_ in m}),'| 5:',sorted({(a,b,c) for a,b,c,_ in mono(P,5)}) if k==6 else '')
