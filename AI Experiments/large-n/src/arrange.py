#!/usr/bin/env python3
"""arrange.py n use.txt which dirs.txt profiles.txt base out     constructs the arrangement of a fence as a sequence of runs (certificate for check_arr.py)
Lines: "H n d8"            d8 = 8 sum Delta
       "A type  code ... : count ..."      how many pieces of the group (type, profile of each used option) take each used option
       "R k s a c code m"                  m pieces of class (a,c), direction arc k, sign s (vector (a, s c) in the frame of the arc), profile code
       "Q k s a c code a2 c2 code2 m"      m times a pair (first, second)
       "C k a c"                           corner piece between arc k and k+1
"""
import sys, collections, random
def main():
    n=int(sys.argv[1]); which=int(sys.argv[3]); R=random.Random(1)
    # use of the types
    uses=[]; m=0
    for l in open(sys.argv[2]):
        if l[0]=='M':
            m+=1
            if m==which: Mline=list(map(int,l.split()[1:]))
        elif l[0]=='U' and m==which:
            x,y=l[2:].split(':'); x=list(map(int,x.split())); y=list(map(int,y.split()))
            opts=[tuple(x[2+5*i:7+5*i]) for i in range(x[1])]; uses.append([(opts[y[i]],y[i+1]) for i in range(0,len(y),2)])
    groups=[]
    for l in open(sys.argv[5]):
        w=l.split()
        if w[0]=='J': groups.append((int(w[1]),int(w[2]),[w[i+4] for i in range(3,len(w),5)]))
    out=open(sys.argv[7],'w'); print("H",n,Mline[0],file=out)
    pool=collections.defaultdict(collections.Counter); corners=collections.Counter()
    left=[[q for o,q in u] for u in uses]
    bytype=collections.defaultdict(list)
    for g in groups: bytype[g[0]].append(g)
    for t,gs in bytype.items():
        u=uses[t]; alloc=[[0]*len(u) for _ in gs]; rest=[g[1] for g in gs]
        for j in sorted(range(len(u)),key=lambda j:u[j][1]):                 # small quotas first
            q=u[j][1]
            for i in sorted(range(len(gs)),key=lambda i:-rest[i]):
                if gs[i][2][j]=='9999' or not q: continue
                x=min(q,rest[i]); alloc[i][j]+=x; rest[i]-=x; q-=x
            assert q==0, ("no valid placement",t,u[j])
        for g,al in zip(gs,alloc):
            print("A",t,*g[2],":",*al,file=out)
            for j,x in enumerate(al):
                if x:
                    a,c,D=u[j][0][:3]
                    if D==1: corners[a,c]+=x
                    else: assert D==0; pool[a,c][g[2][j]]+=x
    assert sum(corners.values())==4, corners
    S=max(max(int(c[0]),int(c[1])) for p in pool.values() for c in p)       # largest depth of a protrusion
    uni=lambda c: c[0]=='0' and c[1]=='0' and int(c[2])>=S and int(c[3])>=S
    selfc=lambda c: int(c[0])<=int(c[2]) and int(c[1])<=int(c[3])
    # directions: units per family
    fam=collections.OrderedDict()
    for l in open(sys.argv[4]):
        w=l.split()
        if w[0]=='R':
            A,C,k,p,q=map(int,w[1:])
            t=fam.setdefault((A,C),{})
            if C: t[k,1]=p; t[k,-1]=q
            else: t[k,0]=p+q
    runs=[]                                                                     # (k, slope, text)
    totalclasses=0
    for (A,C),target in fam.items():
        cl=[z for z in pool if z[1]*A==C*z[0]]
        cl.sort(reverse=True); totalclasses+=len(cl)
        assert all(z[0]%A==0 for z in cl)
        size={z:sum(pool[z].values()) for z in cl}; units=sum(size[z]*(z[0]//A) for z in cl); assert units==sum(target.values()),(A,C)
        B=list(target); h={b:{z:size[z]*target[b]//units for z in cl} for b in B}
        res={b:target[b]-sum(h[b][z]*(z[0]//A) for z in cl) for b in B}
        for z in cl:
            for _ in range(size[z]-sum(h[b][z] for b in B)):
                b=max(B,key=lambda b:res[b]); h[b][z]+=1; res[b]-=z[0]//A
        tries=0
        while any(res.values()):
            tries+=1; assert tries<300000,("recombine",A,C,target,size,res)
            b1,b2=R.sample(B,2)
            pick=lambda b:[R.choice([z for z in cl if h[b][z]]) for _ in range(R.randint(0,2))] if any(h[b][z] for z in cl) else []
            p,q=pick(b1),pick(b2)
            if any(h[b1][z]<p.count(z) for z in p) or any(h[b2][z]<q.count(z) for z in q): continue
            t=(sum(z[0] for z in q)-sum(z[0] for z in p))//A
            if abs(res[b1]-t)+abs(res[b2]+t)<=abs(res[b1])+abs(res[b2]):
                res[b1]-=t; res[b2]+=t
                for z in p: h[b1][z]-=1; h[b2][z]+=1
                for z in q: h[b2][z]-=1; h[b1][z]+=1
        assert all(x>=0 for b in B for x in h[b].values())
        # profiles per direction, proportional; the rest greedily
        code={b:{z:collections.Counter() for z in cl} for b in B}
        for z in cl:
            rest=collections.Counter()
            for c,m in pool[z].items():
                s=0
                for b in B: x=m*h[b][z]//size[z]; code[b][z][c]=x; s+=x
                rest[c]=m-s
            order=sorted(rest,key=lambda c:uni(c))
            i=0; lack={b:h[b][z]-sum(code[b][z].values()) for b in B}
            for c in order:
                while rest[c]:
                    b=max(B,key=lambda b:lack[b]); assert lack[b]>0; code[b][z][c]+=1; lack[b]-=1; rest[c]-=1
        for b in B:
            U=collections.Counter(); seq=[]
            for z in cl:
                for c,m in code[b][z].items():
                    if uni(c) and m: U[z,c]+=m
            def takeU(m=1):
                (z,c),x=U.most_common(1)[0]; assert x>=m+0,("universal pieces missing",A,C,b); U[z,c]-=m; return z,c
            k,s=b
            if not any(h[b].values()): continue
            z0,c0=takeU(); seq.append(("R",k,s,*z0,c0,1))
            for z in cl:
                for c,m in sorted(code[b][z].items()):
                    if uni(c) or not m: continue
                    if selfc(c):
                        z1,c1=takeU(); seq+=[("R",k,s,*z,c,m),("R",k,s,*z1,c1,1)]
                    else:
                        while m:
                            (z1,c1),x=U.most_common(1)[0]; assert x>0,"universal pieces missing"; x=min(m,(x+1)//2); U[z1,c1]-=x; m-=x; seq.append(("Q",k,s,*z,c,*z1,c1,x))
            for (z,c),m in U.items():
                if m: seq.append(("R",k,s,*z,c,m))
            if s<0: seq=[("Q",r[1],r[2],*r[6:9],*r[3:6],r[9]) if r[0]=="Q" else r for r in reversed(seq)]
            runs.append((k,s*C/A,seq))
    assert totalclasses==len(pool)
    cs=[z for z,m in corners.items() for _ in range(m)]
    runs.sort(key=lambda r:r[:2])
    for k in range(4):
        for r in runs:
            if r[0]==k:
                for q in r[2]: print(*q,file=out)
        print("C",k,*cs[k],file=out)
    print("END",file=out); print("runs written; depth",S)
main()
