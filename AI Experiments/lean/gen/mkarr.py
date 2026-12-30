#!/usr/bin/env python3
"""mkarr.py n k0 delta area dir: (untrusted) lower bound data for goal_n. dir = build folder of large-n/run.py (with the stricter placement rule of the formal layout criterion): u{n}.txt, d{n}.ms, d{n}.dirs.
Reads tmp/lay{n}/ (gen/lay.sh); writes data/lay{n}/*.txt (results of the parts, assignment, arrangement) and Fences/G{n}_i.lean, Fences/L{n}.lean"""
import sys,os,re,collections,subprocess,glob
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
n,k0,de,area=map(int,sys.argv[1:5]); B=sys.argv[5]; D=f'tmp/lay{n}'; O=f'data/lay{n}'; os.makedirs(O,exist_ok=True)
cuts=[int(x) for x in open(D+'/cuts.txt').read().split()]; N=len(cuts)-1
s=open(f'Fences/Data{n}.lean').read(); L=[tuple(map(int,x)) for x in re.findall(r'⟨(\d+), (\d+), (\d+)⟩',s[:s.index('def B ')])]
g={}
def G(a,c):
    if (a,c) not in g: g[a,c]=sum(m*max(a*(b+e),(a+c)*b) for b,e,m in L)
    return g[a,c]
groups=collections.Counter(); ddt=0
for i in range(N):
    ls=open(f'{D}/{i}.txt').read().split('\n'); out=[ls[0]]; ddt+=int(ls[0])
    for l in ls[1:]:
        w=l.split()
        if not w: continue
        key=[]
        for j in range(1,len(w),8):
            t=w[j:j+8]
            key+=t[:5]+(['0','0','0','0'] if t[5]=='9999' else ['2',t[6],t[7],'0'] if t[5]=='C' else ['1',t[6],t[7],t[5]])
        out.append(' '.join([w[0],str(len(key)//9)]+key)); groups[tuple(map(int,key))]+=int(w[0])
    open(f'{O}/{i+1}.txt','w').write('\n'.join(out)+'\n')
print(len(groups),'groups',sum(groups.values()),'pieces')
# types and quotas from the C++ list of uses
ms=open(f'{B}/d{n}.ms').readline().split(); blk=None; quota=collections.defaultdict(collections.Counter)
for l in open(f'{B}/u{n}.txt'):
    if l[0]=='M': blk=l.split()[1:]==ms or l.split()==ms
    elif l[0]=='U' and blk:
        x,y=l[2:].split(':'); x=list(map(int,x.split())); y=list(map(int,y.split())); op=[tuple(x[2+5*i:7+5*i]) for i in range(x[1])]
        gm=max(G(o[0],o[1]) for o in op); kept=[o for o in op if G(o[0],o[1])+de>=gm]; b=kept[0][4]; ty=tuple(o[:4]+(o[4]-b,) for o in kept)
        for i in range(0,len(y),2):
            o=op[y[i]]; quota[ty][o[:4]+(o[4]-b,)]+=y[i+1]; assert o in kept,("used option was dropped",o,op)
ty_of=lambda k:tuple(k[i:i+5] for i in range(0,len(k),9))
byty=collections.defaultdict(list)
for k,c in groups.items(): byty[ty_of(k)].append((k,c))
types=list(byty); assert set(types)==set(quota),(set(types)^set(quota))
for t in types: assert sum(quota[t].values())==sum(c for k,c in byty[t]),t
P=f'{D}/arr'; J=collections.OrderedDict()
with open(P+'.u','w') as fu:
    print('M',*ms[-(len(ms)//3*3+1):] if ms[0]!='M' else ms[1:],file=fu)
    for ti,t in enumerate(types):
        us=[(i,quota[t][o]) for i,o in enumerate(t) if quota[t][o]]
        print('U',sum(quota[t].values()),len(t),*[' '.join(map(str,o)) for o in t],':',*[z for u in us for z in u],file=fu)
        for k,c in byty[t]:
            cl=[k[9*i+5:9*i+9] for i,_ in us]; code=tuple('9999' if z[0]==0 else 'C000' if z[0]==2 else '%04d'%z[3] for z in cl)
            J.setdefault((ti,code),[]).append((k,c))
    print('END',file=fu)
with open(P+'.p','w') as fp:
    for (ti,code),v in J.items():
        t=types[ti]; us=[(o,quota[t][o]) for o in t if quota[t][o]]
        print('J',ti,sum(c for k,c in v),*[f' {o[0]} {o[1]} {o[2]} {q} {z}' for (o,q),z in zip(us,code)],file=fp)
    print('END',file=fp)
r=subprocess.run([sys.executable,f'{B}/../src/arrange.py',str(n),P+'.u','1',f'{B}/d{n}.dirs',P+'.p','0',P+'.a'],capture_output=True,text=True); print(r.stdout[-300:],r.stderr[-1500:]); assert r.returncode==0
# distribution over the groups and the arrangement
al=[]; runs=[]
sl=lambda s,a,c,code:f'{1 if int(s)>=0 else 0} {int(a)//2} {int(c)//2} {int(code)}'
for l in open(P+'.a'):
    w=l.split()
    if w[0]=='A':
        i=w.index(':'); ti=int(w[1]); x=list(map(int,w[i+1:])); t=types[ti]; us=[j for j,o in enumerate(t) if quota[t][o]]
        for k,c in J[ti,tuple(w[2:i])]:
            y=[0]*len(t); r=c
            for z,j in enumerate(us):
                q=min(r,x[z]); y[j]+=q; x[z]-=q; r-=q
            assert r==0; al.append(' '.join(map(str,(len(t),)+k+tuple(y))))
        assert not any(x)
    elif w[0]=='R': runs.append(f'{w[6]} {sl(*w[2:6])}')
    elif w[0]=='Q': runs.append(f'{w[9]} {sl(*w[2:6])} {sl(w[2],*w[6:9])}')
    elif w[0]=='C': runs.append(f'-1 {(int(w[2])-1)//2} {(int(w[3])+1)//2}')
open(f'{O}/al.txt','w').write('\n'.join(al)+'\n'); open(f'{O}/runs.txt','w').write('\n'.join(runs)+'\n')
print(len(al),'allocations',len(runs),'blocks; files',sum(os.path.getsize(f) for f in glob.glob(O+'/*'))/1e6,'MB')
for f in glob.glob(f'Fences/G{n}_*.lean'): os.remove(f)
for i in range(N):
    open(f'Fences/G{n}_{i+1}.lean','w').write(f'''import Fences.ComputeLay
import Fences.Data{n}

/-! Part {i+1} of {N} of the pass with placements, n = {n} (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data{n}
def l{i+1} : Lay.LRes := Lay.rdRes (include_str "../data/lay{n}/{i+1}.txt")
theorem lay_{i+1} : Lay.partL B.P.L B.A {de} {n} {k0} {cuts[i]} {cuts[i+1]} l{i+1} = true := by native_decide
end Fences.Data{n}
''')
imp=''.join(f'import Fences.G{n}_{i+1}\n' for i in range(N)); steps=''.join(f'  have h{i+1} := h{i}.step (by norm_num) lay_{i+1}\n' for i in range(N))
open(f'Fences/K{n}.lean','w').write(f'''{imp}
/-! Assignment of the pieces and the arrangement, n = {n} (`native_decide`; build with LIB=1). The data files need not be trusted. -/

namespace Fences.Data{n}
def al : List Lay.Alloc := Lay.rdAl (include_str "../data/lay{n}/al.txt")
def runs : List Lay.RunL := Lay.rdRuns (include_str "../data/lay{n}/runs.txt")
theorem lay_fin : Lay.finL {n} 2 {area} [{', '.join(f'l{i+1}' for i in range(N))}] al runs = true := by native_decide
theorem lay_states : (Fast.genS {k0} Fast.start).length ≤ {cuts[-1]} := by native_decide
end Fences.Data{n}
''')
open(f'Fences/L{n}.lean','w').write(f'''import Fences.LayFinal
import Fences.K{n}

/-! The lower bound for n = {n} from {N} parts of the pass with placements and the arrangement. -/

namespace Fences.Data{n}
theorem lower : ∃ F, IsFence {n} F ∧ ∃ R, IsRegion F R ∧ R.card = {area} := by
  have h0 := Lay.doneL_zero {n} {k0}
{steps}  exact Lay.lower_bound_lay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h{N} lay_states lay_fin
end Fences.Data{n}
''')
