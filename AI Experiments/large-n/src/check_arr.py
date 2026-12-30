#!/usr/bin/env python3
"""check_arr.py arrangement use.txt which profiles.txt base N    checks that an arrangement of runs describes a valid fence, prints its area.
Checked: every piece exactly once; vectors closed and sorted by direction; rule for neighbouring profiles; the four arcs do not touch each other; the area."""
import sys, collections
from fractions import Fraction
def main():
    arr,usef,which,prof,base,N=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6])
    uses=[]; m=0
    for l in open(usef):
        if l[0]=='M': m+=1
        elif l[0]=='U' and m==which:
            x,y=l[2:].split(':'); x=list(map(int,x.split())); y=list(map(int,y.split()))
            uses.append([tuple(x[2+5*y[i]:7+5*y[i]]) for i in range(0,len(y),2)])
    groups={}
    for l in open(prof):
        w=l.split()
        if w[0]=='J': groups[int(w[1]),tuple(w[7::5])]=int(w[2])
    A000105={5:12,6:35,7:108,8:369,9:1285,10:4655,11:17073,12:63600,13:238591,14:901971,15:3426576,16:13079255,17:50107909,18:192622052,19:742624232,20:2870671950,21:11123060678,22:43191857688,23:168047007728,24:654999700403,25:2557227044764,26:9999088822075}
    assert sum(groups.values())==N
    L=[l.split() for l in open(arr)]; assert L[0][0]=='H' and L[-1]==['END']; n=int(L[0][1]); assert N==A000105[n]
    d=base; have=collections.Counter(); D=0; done=set()
    for w in L:
        if w[0]!='A': continue
        i=w.index(':'); key=(int(w[1]),tuple(w[2:i])); al=list(map(int,w[i+1:])); assert key not in done and min(al)>=0 and sum(al)==groups[key]; done.add(key)
        for o,c,x in zip(uses[key[0]],key[1],al):
            if x: assert c!='9999'; d+=x*o[4]; D+=x*o[2]; have[o[0],o[1],o[2],c if o[2]==0 else 'C']+=x
    assert done==set(groups) and D==4 and d==int(L[0][2])
    # walk through the runs
    rot=lambda x,y,k: [(x,y),(-y,x),(-x,-y),(y,-x)][k]
    x=y=cross=0; items=[]; S=0
    for w in L:
        if w[0]=='R': k,s,a,c=map(int,w[1:5]); m=int(w[6]); steps=[(a,c,w[5])]
        elif w[0]=='Q': k,s,a,c=map(int,w[1:5]); m=int(w[9]); steps=[(a,c,w[5]),(int(w[6]),int(w[7]),w[8])]
        elif w[0]=='C': k,a,c=map(int,w[1:]); s=1; m=1; steps=[(a,c,'C')]
        else: continue
        assert m>0 and (s in (1,-1) and c>0 or s==0 and c==0) and a>c-(w[0]=='C')
        # A corner vector is laid out below as (a, c): a along arc k, c along arc k+1. The profile of a corner option (profile.h, D = 1) only
        # certifies that SOME placement with in-edge at x = 0 and out-edge at y = vy exists, with vx, vy > 0; it does not record whether
        # vx = a, vy = c or vx = c, vy = a. For a diagonal corner (a = c) both are the same, so the layout is the certified one. A non-diagonal
        # corner would need the orientation of its placement, which is not available here, so it is rejected instead of assumed.
        if w[0]=='C': assert a==c, ("non-diagonal corner: orientation of its placement is not certified",w)
        ta=sum(z[0] for z in steps); tc=sum(z[1] for z in steps)
        for a1,c1,code in steps: have[a1,c1,1 if code=='C' else 0,code]-=m; assert a1*tc==c1*ta
        vx,vy=rot(ta*m,s*tc*m,k); x0,y0=x,y; cross+=x*vy-y*vx; x+=vx; y+=vy
        items.append((w[0],k,s,steps,m,(x0,y0),(x,y)))
        for z in steps:
            if z[2]!='C': S=max(S,int(z[2][0]),int(z[2][1]))
    assert (x,y)==(0,0) and not any(have.values())
    area8=cross+d; assert area8%8==0
    # direction order and neighbour rule
    P=lambda c:tuple(map(int,c))
    def junction(p,q,s,t):                       # p, q: profiles; s, t: signs of consecutive pieces of the same arc
        (sl,sr,f,g),(sl2,sr2,f2,g2)=P(p),P(q)
        if s==t==1: return sl2<=f and sr<=g2
        if s==t==-1: return sl<=f2 and sr2<=g        # mirror image: q comes first
        if s==t==0: return True                     # flat pieces: no protrusion, clean (guaranteed by the program profiles)
        if s==-1 and t==0: return sl==0             # protrusion of the falling piece at its out-line is sl in the mirrored frame
        if s==0 and t==1: return sl2==0
        return False                               # falling -> rising without a flat piece in between is not allowed
    arcs=[[] for _ in range(4)]; cor=[]; cur=0; prev=None
    for it in items:
        kind,k,s,steps,m,p0,p1=it
        assert k==cur
        if kind=='C':
            assert steps[0][0]>1 and prev and prev[0]==1 and P(prev[1])[1]==0       # the last piece before a corner rises and does not protrude at its out-line
            cor.append(it); cur+=1; prev=None; continue
        slope=Fraction(s*steps[0][1],steps[0][0])
        if prev is None: assert s==-1 and P(steps[0][2])[1]==0    # the first piece after a corner falls; at its in-line (mirrored: out) no protrusion
        else:
            assert slope>=prev[2] and junction(prev[1],steps[0][2],prev[0],s)
        if len(steps)==2: assert junction(steps[0][2],steps[1][2],s,s)
        if m>1: assert junction(steps[-1][2],steps[0][2],s,s)
        prev=(s,steps[-1][2],slope); arcs[k].append(it)
        assert min(z[0] for z in steps)//2 >= S+2                   # protrusions stay inside the neighbouring strip; those from both sides are separated by the attachment rows
    assert cur==4 and len(cor)==4
    # different arcs. Box of a run in the frame of arc k (doubled coordinates), using: a cell is at most n-(a+c)/2 rows above/below the rows of the attachment edges
    def box(it,k):
        kind,_,s,steps,m,p0,p1=it; ex=max(2*n-z[0]-z[1] for z in steps)+1
        q=[rot(*p,(4-k)%4) for p in (p0,p1)]; xs=sorted(z[0] for z in q); ys=sorted(z[1] for z in q); r=2*S
        if it[1]%2==k%2: return xs[0]-r,xs[1]+r,ys[0]-ex,ys[1]+ex
        return xs[0]-ex,xs[1]+ex,ys[0]-r,ys[1]+r
    for k in range(4):
        Y=rot(*cor[k][6],(4-k)%4)[1]                               # height of the out-line of corner k: arc k+1 lies above it
        nxt=[box(it,k) for it in arcs[(k+1)%4]]; x1=min(b[0] for b in nxt); other=[box(it,k) for it in arcs[(k+2)%4]]; y2=min(b[2] for b in other)
        # the corner piece lies in x >= Xc, y <= Y and within 2n of its attachment edges
        Xc=rot(*cor[k][5],(4-k)%4)[0]; Cb=(Xc,Xc+4*n,Y-4*n,Y)
        far=lambda b:b[1]+2<=Cb[0] or Cb[1]+2<=b[0] or b[3]+2<=Cb[2] or Cb[3]+2<=b[2]
        assert all(far(b) for b in other) and all(far(box(it,k)) for it in arcs[(k+3)%4])
        for j in range(1,4):
            for p in cor[(k+j)%4][5:7]: q=rot(*p,(4-k)%4); assert far((q[0]-4*n,q[0]+4*n,q[1]-4*n,q[1]+4*n))
        for it in arcs[k]:
            b=box(it,k); assert b[3]<=Y-2 or b[1]+2<=x1, ("arcs",k,it)
            assert b[3]+2<=y2
    print(f"VALID ARRANGEMENT n={n} pieces={N} runs={len(items)} largest protrusion={S} area={area8//8}")
main()
