"""writes the word tables; path given by entry heading, moves, exit heading"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
from words import *
def opt(h0,mv,h1,rl):
    h=[DIRS['ENWS'.index(z)] for z in h0+mv+h1]; k=len(h)-1
    u=[((a[0]+b[0])*H,(a[1]+b[1])*H) for a,b in zip(h,h[1:])]; t=[a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:])]
    A=sum(u[i][0]*u[j][1]-u[i][1]*u[j][0] for i in range(k) for j in range(i+1,k)); D=sum(t)
    x=abs(sum(a for a,_ in u)); y=abs(sum(b for _,b in u)); p,q=abs(x-y),x+y
    e=A-Fr(3,2)*D+rl
    return dict(w=''.join({1:'L',0:'S',-1:'R'}[z] for z in t),x=x,y=y,p=p,q=q,A=A,D=D,al=alpha(p,q),e=e,s=7*q+alpha(p,q)+abs(e))
def g(t):
    t=Fr(t); n,f=divmod(abs(t),1); assert f in (0,H)
    return '$'+('-' if t<0 else '')+(str(n) if n or not f else '')+(r'\half' if f else '')+'$'
def row(name,h0,mv,h1,rl,full=True):
    o=opt(h0,mv,h1,rl)
    return ' & '.join([name,hd(h0,mv,h1),r'\textsf{%s}'%o['w'],'$(%d,%d)$'%(o['p'],o['q']),g(o['al']),g(o['A']),g(o['D'])]+([g(rl)] if not full else [])+[g(o['e']),g(o['s'])])
AR=dict(E=r'\rightarrow',N=r'\uparrow',W=r'\leftarrow',S=r'\downarrow')
hd=lambda a,m,b:'$%s\\;%s\\;%s$'%(AR[a],''.join(AR[z] for z in m),AR[b])
noword=lambda r:' & '.join(c for i,c in enumerate(r.split(' & ')) if i!=2)
ENDS=(('E','E'),('E','N'),('N','E'),('N','N'))
if __name__=='__main__':
    R=[[noword(row(n if i==0 else '',a,mv,b,0)) for i,(a,b) in enumerate(ENDS)] for n,mv in zip('ILNVWZ',('EEEE','EEEN','EENE','EENN','ENEN','ENNE'))]
    L=[R[i][j]+' & & '+R[i+3][j]+r'\\'+(r'[3pt]' if j==3 and i<2 else '') for i in range(3) for j in range(4)]
    open('tab-five.tex','w').write('\n'.join(L)+'\n')
    L=[]
    for mv in ('EEN','ENE'):
        for a,b in ENDS:
            o=opt(a,mv,b,0); L.append(' & '.join([hd(a,mv,b),r'\textsf{%s}'%o['w'],'$(%d,%d)$'%(o['p'],o['q']),g(o['al']),g(o['A']),g(o['D']),g(o['e'])]))
    open('tab-four.tex','w').write('\n'.join(L[i]+' & & '+L[i+4]+r'\\' for i in range(4))+'\n')
    L=[row('X' if i+rl==0 else '',a,mv,b,rl,False)+r'\\' for mv,rl in (('EE',0),('EN',2)) for i,(a,b) in enumerate(ENDS)]
    L[-1]+='[3pt]'
    L+=[row('U' if i==0 else '',a,'SEEN',b,0,False)+r'\\' for i,(a,b) in enumerate(ENDS[:2])]
    open('tab-three.tex','w').write('\n'.join(L)+'\n')
