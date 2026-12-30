// harmonics.cpp N: exact enumeration of the fixed polyominoes with n <= N cells (Redelmeier); integer sums over all ordered pairs of cells of H4(d) = Re(d1+i d2)^4, |d|^4, |d|^2 for the difference d. data/harmonics20.txt: N = 20 (about 20 min, one thread).
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef __int128 I;typedef long long ll;int N;
struct S{ll n,x,y,a,b,c;};// complex power sums
static double tot[40][6];static ll cnt[40];
static signed char vis[80][80];static int px[40],py[40];
struct M{ll r1,i1,r2,i2,r3,i3,r4,i4,q,rq,iq,qq;};//w,w2,w3,w4,|w|2,w|w|2,|w|4
static M st[40];
static void add(const M&a,M&b,ll x,ll y){ll x2=x*x-y*y,y2=2*x*y,x3=x2*x-y2*y,y3=x2*y+y2*x,x4=x2*x2-y2*y2,y4=2*x2*y2,q=x*x+y*y;
 b=a;b.r1+=x;b.i1+=y;b.r2+=x2;b.i2+=y2;b.r3+=x3;b.i3+=y3;b.r4+=x4;b.i4+=y4;b.q+=q;b.rq+=x*q;b.iq+=y*q;b.qq+=q*q;}
static void rec(int n,int*u,int nu,int*all){// u: untried list
 while(nu){int c=u[--nu];int x=c%80,y=c/80;add(st[n],st[n+1],x-40,y-1);const M&m=st[n+1];int k=n+1;cnt[k]++;
  ll h=2*k*m.r4-8*(m.r3*m.r1-m.i3*m.i1)+6*(m.r2*m.r2-m.i2*m.i2);
  // sum |w-w'|^4 = sum (|w|^2+|w'|^2-2 w.w')^2
  ll f=2*k*m.qq+2*m.q*m.q-8*(m.rq*m.r1+m.iq*m.i1);
  // 4 sum (w.w')^2 = 2 sum (|w|^2|w'|^2 + Re(w^2 conj w'^2))
  f+=2*(m.q*m.q+m.r2*m.r2+m.i2*m.i2);
  tot[k][0]+=h;tot[k][1]+=f;tot[k][2]+=2*k*m.q-2*(m.r1*m.r1+m.i1*m.i1);
  if(k<N){int v[200];memcpy(v,u,nu*sizeof(int));int nv=nu;int add_[4],na=0;static const int D[4]={1,-1,80,-80};
   for(int d=0;d<4;d++){int e=c+D[d];int ey=e/80,ex=e%80;if(ey<1||(ey==1&&ex<40)||vis[ey][ex])continue;vis[ey][ex]=1;v[nv++]=e;add_[na++]=e;}
   rec(k,v,nv,all);for(int i=0;i<na;i++)vis[add_[i]/80][add_[i]%80]=0;}}
}
int main(int c,char**v){N=atoi(v[1]);int u[200];u[0]=80+40;vis[1][40]=1;memset(st,0,sizeof st);rec(0,u,1,0);
 for(int k=2;k<=N;k++)printf("%d %lld  H4 %.0f  r4 %.0f  r2 %.0f  H4/r4 %.6f\n",k,cnt[k],tot[k][0],tot[k][1],tot[k][2],tot[k][0]/tot[k][1]);}
