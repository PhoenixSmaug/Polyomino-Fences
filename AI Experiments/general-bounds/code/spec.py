#!/usr/bin/env python3
"""Transfer matrices on cylinders (built by xfer.cpp; exact integers and weights) and their eigenvalues (ARPACK, floating point). Used by levels.py, cylinder_test.py, nonreal_test.py.
Needs scipy. The library is compiled into a temporary folder, or taken from the environment variable XFER_LIB."""
import ctypes as C, numpy as np, sys, os, warnings, tempfile, subprocess, atexit, shutil; warnings.filterwarnings('ignore')
import scipy.sparse.linalg as sl
_p=os.environ.get('XFER_LIB')
if not _p:
    _d=tempfile.mkdtemp(); atexit.register(shutil.rmtree,_d,True); _p=os.path.join(_d,'libxfer.so')
    subprocess.check_call(['g++','-O2','-std=c++17','-shared','-fPIC','-o',_p,os.path.join(os.path.dirname(os.path.abspath(__file__)),'xfer.cpp')])
_l=C.CDLL(_p)
_l.build.restype=C.c_void_p;_l.build.argtypes=[C.c_int]*3+[C.c_long]
for f in('A0','B0'):getattr(_l,f).restype=C.POINTER(C.c_int);getattr(_l,f).argtypes=[C.c_void_p,C.c_int]
_l.nst.restype=C.c_long;_l.nst.argtypes=[C.c_void_p,C.c_int];_l.stages.argtypes=[C.c_void_p];_l.fre.argtypes=[C.c_void_p]
_l.ST.restype=C.POINTER(C.c_uint64);_l.ST.argtypes=[C.c_void_p];_l.ROT.restype=C.POINTER(C.c_int);_l.ROT.argtypes=[C.c_void_p]
_l.app.argtypes=[C.c_void_p,C.c_int]+[C.c_void_p]*3+[C.c_int]*2
class T:
    def __init__(s,model,kind,L,maxn=4000000):
        s.model,s.kind,s.L=model,kind,L; s.h=_l.build(model,kind,L,maxn)
        if not s.h: raise MemoryError('too many states')
        s.S=_l.stages(s.h); s.n=_l.nst(s.h,0); s.ns=[_l.nst(s.h,i) for i in range(s.S)]
        s.rot=np.ctypeslib.as_array(_l.ROT(s.h),(s.n,)).copy(); s.st=np.ctypeslib.as_array(_l.ST(s.h),(s.n,)).copy()
        assert s.rot.min()>=0
        s.sgn=1; s.circ=L*(2**.5 if kind else 1); s.a=2**-.5 if kind else 1.
    def __del__(s):
        if getattr(s,'h',None): _l.fre(s.h)
    def weights(s,z,Q=1.): s.w=np.array([1.,z,0,0,0]) if s.model==0 else np.array([1.,z,1-z,(1-z)*Q,Q]); return s
    def mul(s,x,tr=False):
        cp=np.iscomplexobj(x); x=np.ascontiguousarray(x,dtype=complex if cp else float)
        for i in (range(s.S-1,-1,-1) if tr else range(s.S)):
            y=np.zeros(s.ns[i] if tr else s.ns[(i+1)%s.S],dtype=x.dtype); _l.app(s.h,i,s.w.ctypes.data,x.ctypes.data,y.ctypes.data,int(cp),int(tr)); x=y
        return x
    def proj(s,x,j):
        """projection to momentum 2 pi j/L"""
        L=s.L; y=x.astype(complex) if j%L and 2*j%L else x.copy(); t=x
        for r in range(1,L):
            u=np.empty_like(t); u[s.rot]=t; t=u; ph=np.exp(-2j*np.pi*j*r/L); y=y+t*(ph if j%L and 2*j%L else ph.real)
        return y/L
    def eig(s,j=0,k=8,vec=False,tol=1e-10,tr=False):
        cp=bool(j%s.L and 2*j%s.L); dt=complex if cp else float; rng=np.random.default_rng(1)
        f=lambda x:s.proj(s.mul(s.proj(x.ravel().astype(dt),j),tr),j)
        if s.n<=400:
            M=np.array([f(e) for e in np.eye(s.n)]).T; ev,V=np.linalg.eig(M)
        else:
            v0=s.proj(rng.random(s.n).astype(dt),j); A=sl.LinearOperator((s.n,s.n),matvec=f,dtype=dt); ev,V=sl.eigs(A,k=k,which='LM',v0=v0,tol=tol,ncv=max(4*k,40))
        o=np.argsort(-abs(ev))[:k]; ev=ev[o]
        if s.kind and j%s.L:   # half-step shift of the slices: remove the phase
            q=np.pi*j/s.L; ev=ev*np.exp(s.sgn*1j*q)
        return (ev,V[:,o]) if vec else ev
    def E(s,ev,L0=1.): return -np.log(np.asarray(ev,complex)/L0)/s.a      # energies per unit length
ZC=1/4.0625696
def fmt(e): return f'{e.real:.4f}'+(f'{abs(e.imag):+.4f}i' if abs(e.imag)>1e-6 else '')
