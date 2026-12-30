#!/usr/bin/env python3
"""norm.py reference factor   weights file "NORM p q a c m ...": W = factor * g/4, g from the reference line 'd a c m ...' (possibly of n-1, factor about 4)"""
import sys
v=list(map(int,open(sys.argv[1]).readline().split()))[1:]; L=[z for z in zip(v[::3],v[1::3],v[2::3])]; s=next((m for a,c,m in L if a==0),1)
print("NORM",int(float(sys.argv[2])*10**6),4*10**6*s,*(x for z in L if z[0] for x in z))
