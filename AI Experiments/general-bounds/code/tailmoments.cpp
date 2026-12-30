// tailmoments.cpp N THREADS: E l^2/(E l)^2 and E l^4/(E l)^4, l = longest distance between cell centres; complete enumeration of the fixed polyominoes with n <= N cells (Redelmeier). data/tail17.txt: N = 17.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <vector>
#include <omp.h>
typedef long long ll; const int MX=20,S=2*MX+4; int N;
struct W{ll h[MX+1][2*MX*MX];bool seen[S][MX+2];int px[MX],py[MX],ux[8*MX],uy[8*MX];ll job;int mod,id,sp;
 void rec(int n,int u1,int D){while(u1>0){--u1;int X=ux[u1],Y=uy[u1],k=n+1;if(k==sp&&(job++%mod)!=id)continue;
  px[n]=X;py[n]=Y;int d2=D;for(int i=0;i<n;i++){int a=X-px[i],b=Y-py[i];d2=std::max(d2,a*a+b*b);}
  if(k>=sp||id==0)h[k][d2]++;
  if(k<N){int bx[8*MX],by[8*MX];std::copy(ux,ux+u1+1,bx);std::copy(uy,uy+u1+1,by);int e=u1,c=0,sx[4],sy[4];const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
   for(int d=0;d<4;d++){int A=X+dx[d],B=Y+dy[d];if(B<0||(B==0&&A<MX+1)||seen[A][B])continue;seen[A][B]=1;ux[e]=A;uy[e]=B;e++;sx[c]=A;sy[c]=B;c++;}
   rec(k,e,d2);std::copy(bx,bx+u1+1,ux);std::copy(by,by+u1+1,uy);for(int i=0;i<c;i++)seen[sx[i]][sy[i]]=0;}}}};
int main(int c,char**v){N=atoi(v[1]);int P=atoi(v[2]);std::vector<W*>w(P);
 #pragma omp parallel num_threads(P)
 {int i=omp_get_thread_num();W*q=(W*)calloc(1,sizeof(W));w[i]=q;q->mod=P;q->id=i;q->sp=std::min(9,N);q->ux[0]=MX+1;q->seen[MX+1][0]=1;q->rec(0,1,0);}
 for(int n=2;n<=N;n++){long double z=0,a=0,b=0,d=0;for(int r=0;r<2*MX*MX;r++){ll t=0;for(auto q:w)t+=q->h[n][r];long double l=sqrtl(r);z+=t;a+=t*l;b+=t*l*l;d+=t*l*l*l*l;}
  a/=z;b/=z;d/=z;printf("%2d %.0Lf mean %.4Lf m2 %.5Lf m4 %.5Lf\n",n,z,a,b/(a*a),d/(a*a*a*a));}}
