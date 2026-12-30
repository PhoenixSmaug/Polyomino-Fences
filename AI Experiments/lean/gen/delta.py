#!/usr/bin/env python3
"""delta.py n: smallest margin delta for marginOK (from Fences/Data{n}.lean)"""
import re,sys,os
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),f'../Fences/Data{sys.argv[1]}.lean')).read()
H,MU=map(int,re.search(r'\], (\d+), (\d+), \d+, \d+⟩',s).groups())
g=lambda k:[int(x) for x in re.search(k+r' := \[(.*?)\]',s).group(1).split(',')]
low,core,high=g('low'),g('core'),g('high'); drop=int(re.search(r'drop := (\d+)',s).group(1))
y=16*H*(110001+302*abs(MU)); up=lambda a,b:-(-a//b)
outer=[a+b for l in(low,high) for a,b in zip(l,l[1:])]
print(max(up(drop+y,2*core[0]),max(up(y,l) for l in outer)))
