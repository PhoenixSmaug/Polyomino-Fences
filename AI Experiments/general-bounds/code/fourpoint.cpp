// fourpoint.cpp N THREADS: exact 4-point test, all fixed polyominoes with n <= N cells: B2 = sum_{x,y}(x-y)^2, B4 = sum (x-y)^4 per polyomino, cells as complex numbers. data/fourpoint20.txt: N = 20.
// Prints E Re(B2^2)/E|B2|^2 (spin 4), E Re(B4^2)/E|B4|^2 (spin 8), local exponents,
// and <|B2| cos 4a>/<|B2|>, a = direction of the long inertia axis (floating point sums).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <omp.h>
typedef __int128 I; typedef long long ll; const int MX=20,S=2*MX+4;
struct T{ll c[MX+1]; I r2[MX+1],a2[MX+1],r4[MX+1],a4[MX+1]; double d[MX+1],e[MX+1];};
int N;
struct W{T t; bool seen[S][MX+2]; int ux[8*MX],uy[8*MX]; long job; int mod,id,sp;
 struct M{ll a[9];}; // sums of Re z,Im z,z^2,z^3,z^4
 void tally(int n,const M&m){ const ll*a=m.a; ll x1=a[0],y1=a[1],x2=a[2],y2=a[3],x3=a[4],y3=a[5],x4=a[6],y4=a[7];
  // B2=2(n M2-M1^2); B4=2(n M4-4 M1 M3+3 M2^2)
  ll p=n*x2-(x1*x1-y1*y1),q=n*y2-2*x1*y1; ll u=n*x4-4*(x1*x3-y1*y3)+3*(x2*x2-y2*y2),v=n*y4-4*(x1*y3+y1*x3)+6*x2*y2;
  t.c[n]++; I P=(I)p*p,Q=(I)q*q; t.r2[n]+=P-Q;t.a2[n]+=P+Q; t.r4[n]+=(I)u*u-(I)v*v;t.a4[n]+=(I)u*u+(I)v*v;
  double A=std::sqrt((double)(P+Q)); if(A>0){t.d[n]+=(double)(P-Q)/A;t.e[n]+=A;} }
 void rec(int n,int u1,M m){ while(u1>0){--u1;int X=ux[u1],Y=uy[u1];int k=n+1;
   if(k==sp&&(job++%mod)!=id)continue;
   ll x=X-MX-1,y=Y; M g=m; ll x2=x*x-y*y,y2=2*x*y,x3=x2*x-y2*y,y3=x2*y+y2*x,x4=x2*x2-y2*y2,y4=2*x2*y2;
   g.a[0]+=x;g.a[1]+=y;g.a[2]+=x2;g.a[3]+=y2;g.a[4]+=x3;g.a[5]+=y3;g.a[6]+=x4;g.a[7]+=y4;
   if(k>=sp||id==0)tally(k,g);
   if(k<N){int bx[8*MX],by[8*MX];std::copy(ux,ux+u1+1,bx);std::copy(uy,uy+u1+1,by);int e=u1,c=0,sx[4],sy[4];const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
    for(int d=0;d<4;d++){int A=X+dx[d],B=Y+dy[d];if(B<0||(B==0&&A<MX+1)||seen[A][B])continue;seen[A][B]=1;ux[e]=A;uy[e]=B;e++;sx[c]=A;sy[c]=B;c++;}
    rec(k,e,g);std::copy(bx,bx+u1+1,ux);std::copy(by,by+u1+1,uy);for(int i=0;i<c;i++)seen[sx[i]][sy[i]]=0;}}}
};
int main(int c,char**v){N=atoi(v[1]);int P=atoi(v[2]);std::vector<W*>w(P);
 #pragma omp parallel num_threads(P)
 {int i=omp_get_thread_num();W*q=(W*)calloc(1,sizeof(W));w[i]=q;q->mod=P;q->id=i;q->sp=std::min(9,N);q->ux[0]=MX+1;q->uy[0]=0;q->seen[MX+1][0]=1;W::M m={};q->rec(0,1,m);}
 double pr=0,pr8=0;for(int n=2;n<=N;n++){T s={};for(auto q:w){s.c[n]+=q->t.c[n];s.r2[n]+=q->t.r2[n];s.a2[n]+=q->t.a2[n];s.r4[n]+=q->t.r4[n];s.a4[n]+=q->t.a4[n];s.d[n]+=q->t.d[n];s.e[n]+=q->t.e[n];}
  double r=(double)s.r2[n]/(double)s.a2[n],r8=(double)s.r4[n]/(double)s.a4[n];double L=n>2?log((double)n/(n-1)):1;
  printf("%2d %lld spin4 %.6f (exp %.3f) spin8 %.6f (exp %.3f) <cos4a> %.6f\n",n,s.c[n],r,n>2?log(r/pr)/L:0,r8,n>2?log(r8/pr8)/L:0,s.d[n]/s.e[n]);pr=r;pr8=r8;}}
