#!/usr/bin/env python3
"""prof2p.py use.txt which out table [table ...]    J lines (type, count, used options with quota and profile code) from the .prof files of table.cpp"""
import sys, collections
def main():
    m=0; U=[]; idx={}
    for l in open(sys.argv[1]):
        if l[0]=='M': m+=1
        elif l[0]=='U' and m==int(sys.argv[2]):
            x,y=l[2:].split(':'); x=list(map(int,x.split())); y=list(map(int,y.split())); o=tuple(x[2:]); idx[o]=len(U); U.append((x,list(zip(y[::2],y[1::2]))))
    C=collections.Counter(); need=collections.Counter()
    for t in sys.argv[4:]:
        T=[]
        for l in open(t):
            if l[0]=='T' and l[1]==' ': w=list(map(int,l.split()[1:])); T.append(idx[tuple(w[2:])]); need[T[-1]]+=w[0]
        end=False
        for l in open(t+".prof"):
            w=l.split()
            if w[0]=='P': i=T[int(w[1])]; C[(i,)+tuple(w[3+j] for j,q in U[i][1])]+=int(w[2])
            elif w[0]=='END': end=True
        assert end
    tot=collections.Counter()
    for k,c in C.items(): tot[k[0]]+=c
    assert tot==need and all(tot[i]==U[i][0][0] for i in range(len(U)))
    with open(sys.argv[3],'w') as f:
        for k,c in sorted(C.items()):
            x,use=U[k[0]]; print("J",k[0],c,*(f" {x[2+5*j]} {x[3+5*j]} {x[4+5*j]} {q} {code}" for (j,q),code in zip(use,k[1:])),file=f)
        print("END",file=f)
main()
