// pairs.cpp N THREADS: for all n <= N and d in Z^2 (half plane) the number of pairs (fixed n-omino P, cells x,y of P with y-x = d), infinite lattice; Redelmeier, split over threads by the animals of size 9. data/pairs21.txt: N = 21 (longest run: tens of minutes on several threads).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <thread>
#include <atomic>
using namespace std;typedef unsigned long long u64;static int N,TH;static const int W=80,K0=9;
struct Wk{signed char vis[W*W];int px[40];vector<u64>h[40];int id;long ctr;u64 cnt[40];
 // h[k][d]: number of pairs (last cell added at step k, earlier cell) weighted later by the number of completions; instead histogram per size with prefix update
 vector<int>cur; // current histogram of differences (half plane index)
 void rec(int n,const int*u,int nu){int v[220];memcpy(v,u,nu*sizeof(int));while(nu){int c=v[--nu];
   if(n+1==K0&&(ctr++%TH)!=id)continue;
   int k=n+1;px[n]=c;cnt[k]++;
   if(k<=N){ // add the k-1 new differences to all sizes: pairs are counted by the size at which the animal is reported
     if(k<N){int nv=nu;int add[4],na=0;static const int D[4]={1,-1,W,-W};int vv[220];memcpy(vv,v,nu*sizeof(int));
       for(int d=0;d<4;d++){int e=c+D[d];int ey=e/W,ex=e%W;if(ey<1||(ey==1&&ex<40)||vis[e])continue;vis[e]=1;vv[nv++]=e;add[na++]=e;}
       u64 b[40];memcpy(b,cnt,sizeof b);rec(k,vv,nv);for(int i=0;i<na;i++)vis[add[i]]=0;
       // number of descendants of each size: cnt - b ; plus the animal itself
       for(int s=k;s<=N;s++){u64 q=cnt[s]-b[s]+(s==k);if(q)for(int i=0;i<n;i++)h[s][c-px[i]+W*W]+=q;}}
     else {for(int i=0;i<n;i++)h[k][c-px[i]+W*W]++;}}}}
};
int main(int a,char**v){N=atoi(v[1]);TH=atoi(v[2]);vector<Wk>w(TH);vector<thread>t;
 for(int i=0;i<TH;i++){w[i].id=i;w[i].ctr=0;memset(w[i].vis,0,sizeof w[i].vis);memset(w[i].cnt,0,sizeof w[i].cnt);for(auto&q:w[i].h)q.assign(2*W*W,0);w[i].vis[W+40]=1;t.emplace_back([&,i]{int u=W+40;w[i].rec(0,&u,1);});}
 for(auto&x:t)x.join();
 // sizes below K0 were counted by every thread
 for(int s=1;s<=N;s++){u64 c=0;vector<u64>H(2*W*W,0);for(int i=0;i<TH;i++){c+=w[i].cnt[s];for(int d=0;d<2*W*W;d++)H[d]+=w[i].h[s][d];if(s<K0)break;}
  printf("n %d %llu\n",s,c);for(int d=0;d<2*W*W;d++)if(H[d]){int e=d-W*W;int dy=(e+40+W*W)/W-W,dx=e-dy*W;printf("%d %d %llu\n",dx,dy,H[d]);}}
}
