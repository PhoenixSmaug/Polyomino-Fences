#!/usr/bin/env python3
"""Table "max |D| on complexified circles". boost_table.py [z1,z2,..]; default: the values of the table (3 min). After % the spread of the Pade approximants."""
import os
from series import *
S=Ser(os.path.join(os.path.dirname(os.path.abspath(__file__)),'data/pairs21.txt')); r2=[0]+[sum(c*(x*x+y*y) for c,(x,y) in zip(S.M[n],S.D)) for n in range(1,S.N+1)]
def ser(c,z,g):
    c=bias([mp.mpf(v) for v in c[1:]],g); n=len(c)-1; v=sorted(pade(c,z,a,n-a) for a in(n//2-1,n//2,n//2+1)); return z*v[1]/(1-z/ZC)**g,abs(v[2]-v[0])/abs(v[1])
for zs in (sys.argv[1].split(',') if len(sys.argv)>1 else ('0.15','0.18','0.2','0.21','0.22','0.23')):
    z=mp.mpf(zs); chi,e1=ser(S.chi,z,2); rr,e2=ser(r2,z,2+2*mp.mpf('0.6412')); xi=mp.sqrt(rr/chi); q=1/xi; T=8
    re=[val(S,q*mp.cos(mp.pi/2*i/T),q*mp.sin(mp.pi/2*i/T),z) for i in range(T)]; h=[mp.re(sum(re[i][0]/chi*mp.expjpi(-2*mp.mpf(j*i)/T) for i in range(T)))/T for j in(0,1)]
    o=[];er=[]
    for Y in(.5,1,1.5,2):
        v=[val(S,q*mp.cos(mp.pi/16*t+1j*mp.mpf(Y)),q*mp.sin(mp.pi/16*t+1j*mp.mpf(Y)),z) for t in range(5)]; o.append(max(abs(a) for a,_ in v)/chi); er.append(max(b for _,b in v)/chi)
    print(zs,'&',mp.nstr(xi,4),'&',mp.nstr(h[0],4),'&',mp.nstr(h[1]*1e4,4),'&',' & '.join(mp.nstr(v,4) for v in o),'\\\\','% err series',mp.nstr(e1,2),mp.nstr(e2,2),'real',mp.nstr(max(b for _,b in re)/chi,2),'complex',' '.join(mp.nstr(v,2) for v in er),flush=True)
