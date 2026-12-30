// Site-by-site transfer matrices on cylinders. model 0: site animals; model 1: FK/bond percolation, one marked cluster; model 2: FK, no marked cluster.
// kind 0: axial slices, kind 1: diagonal slices. State: up to 16 cells, 4 bits each. Label 0: empty (animals) / unused cell; FK: label 1 = marked cluster.
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <cstring>
using namespace std; typedef uint64_t u64;
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^(x>>32);}};
struct B{int model,kind,L,S;vector<vector<u64>>st;vector<unordered_map<u64,int,H>>ix;vector<vector<int>>a,b;vector<vector<char>>ca,cb;vector<int>rot;};
typedef int A[17];
static void un(u64 s,A c,int m){for(int i=0;i<m;i++)c[i]=s>>(4*i)&15;}
static u64 pk(A c,int m,int model){int d[40];for(int i=0;i<40;i++)d[i]=-1;int nx=model==0?1:2;if(model)d[1]=1;d[0]=0;u64 r=0;
  for(int i=0;i<m;i++){int v=c[i];if(d[v]<0)d[v]=nx++;r|=(u64)d[v]<<(4*i);}return r;}
static void join(A c,int m,int x,int y){if(x==y)return;int lo=x<y?x:y,hi=x<y?y:x;for(int i=0;i<m;i++)if(c[i]==hi)c[i]=lo;}
static bool other(A c,int m,int i){for(int j=0;j<m;j++)if(j!=i&&c[j]==c[i])return true;return false;}
// codes: animals 0: weight 1 (empty) 1: weight z.  FK 0: 1, 1: p, 2: 1-p, 3: (1-p)Q, 4: Q
struct O{u64 s;int c;};
static int step(const B&t,int s,u64 x,O*o){int L=t.L,m=t.kind?L+1:L,n=0;A c;
  if(t.model==0){
    if(t.kind==0){int i=s;un(x,c,m);bool ok=c[i]==0||other(c,m,i);
      if(ok){A d;memcpy(d,c,sizeof d);d[i]=0;o[n++]={pk(d,m,0),0};}
      A d;memcpy(d,c,sizeof d);if(!d[i])d[i]=20;if(i>0&&d[i-1])join(d,m,d[i],d[i-1]);if(i==L-1&&d[0])join(d,m,d[i],d[0]);o[n++]={pk(d,m,0),1};return n;}
    if(s==L){un(x,c,m);if(c[L]&&!other(c,m,L))return 0;c[L]=0;o[0]={pk(c,m,0),0};return 1;}
    int i=s;un(x,c,m);if(i==0){c[L]=c[0];c[0]=0;A d;memcpy(d,c,sizeof d);o[n++]={pk(d,m,0),0};d[0]=20;if(d[L])join(d,m,d[0],d[L]);if(d[1])join(d,m,d[0],d[1]);o[n++]={pk(d,m,0),1};return n;}
    if(c[i]==0||other(c,m,i)){A d;memcpy(d,c,sizeof d);d[i]=0;o[n++]={pk(d,m,0),0};}
    if(!c[i])c[i]=20;if(c[i+1])join(c,m,c[i],c[i+1]);o[n++]={pk(c,m,0),1};return n;}
  auto vert=[&](int i){un(x,c,m);o[n++]={x,1};bool ot=other(c,m,i);if(!ot&&c[i]==1)return;c[i]=20;o[n++]={pk(c,m,1),ot?2:3};};
  auto hor=[&](int i,int j){un(x,c,m);join(c,m,c[i],c[j]);o[n++]={pk(c,m,1),1};o[n++]={x,2};};
  if(t.kind==0){if(s<L)vert(s);else hor(s-L,(s-L+1)%L);return n;}
  if(s==2*L){un(x,c,m);bool ot=other(c,m,L);if(!ot&&c[L]==1)return 0;c[L]=0;o[0]={pk(c,m,1),ot?0:4};return 1;}
  int i=s/2;if(s&1){hor(i,i+1);return n;}
  if(i==0){un(x,c,m);c[L]=c[0];o[n++]={pk(c,m,1),1};c[0]=20;o[n++]={pk(c,m,1),2};return n;}
  vert(i);return n;}
extern "C"{
void*build(int model,int kind,int L,long maxn){B*t=new B;t->model=model;t->kind=kind;t->L=L;t->S=model==0?(kind?L+1:L):(kind?2*L+1:2*L);int S=t->S;
  t->st.resize(S);t->ix.resize(S);t->a.resize(S);t->b.resize(S);t->ca.resize(S);t->cb.resize(S);
  auto get=[&](int s,u64 x){auto r=t->ix[s].emplace(x,(int)t->st[s].size());if(r.second)t->st[s].push_back(x);return r.first->second;};
  int m=kind?L+1:L;A c;for(int i=0;i<17;i++)c[i]=0;
  if(model==0){c[0]=1;get(0,pk(c,m,0));}else{for(int i=0;i<L;i++)c[i]=2+i;if(model==1)c[0]=1;get(0,pk(c,m,1));}
  vector<size_t>pos(S,0);bool go=true;
  while(go){go=false;for(int s=0;s<S;s++)while(pos[s]<t->st[s].size()){go=true;u64 x=t->st[s][pos[s]++];O o[3];int n=step(*t,s,x,o);int q=(s+1)%S;
      bool e0=n>0&&!(o[0].s==0),e1=n>1&&!(o[1].s==0); // the empty slice is excluded
      t->a[s].push_back(e0?get(q,o[0].s):-1);t->ca[s].push_back(e0?o[0].c:0);t->b[s].push_back(e1?get(q,o[1].s):-1);t->cb[s].push_back(e1?o[1].c:0);
      if((long)t->st[s].size()>maxn){delete t;return 0;}}}
  t->rot.resize(t->st[0].size());for(size_t k=0;k<t->st[0].size();k++){A d;un(t->st[0][k],c,m);for(int i=0;i<17;i++)d[i]=0;for(int i=0;i<L;i++)d[(i+1)%L]=c[i];auto it=t->ix[0].find(pk(d,m,model));t->rot[k]=it==t->ix[0].end()?-1:it->second;}
  for(auto&q:t->ix)unordered_map<u64,int,H>().swap(q);
  return t;}
int stages(void*h){return((B*)h)->S;}
long nst(void*h,int s){return((B*)h)->st[s].size();}
int*A0(void*h,int s){return((B*)h)->a[s].data();}int*B0(void*h,int s){return((B*)h)->b[s].data();}
char*CA(void*h,int s){return((B*)h)->ca[s].data();}char*CB(void*h,int s){return((B*)h)->cb[s].data();}
u64*ST(void*h){return((B*)h)->st[0].data();}int*ROT(void*h){return((B*)h)->rot.data();}
void fre(void*h){delete(B*)h;}
// y = M x for complex vectors, stage s, weights w[5]; transposed version
void app(void*h,int s,const double*w,const double*x,double*y,int cplx,int tr){B*t=(B*)h;long n=t->st[s].size();const int*a=t->a[s].data(),*b=t->b[s].data();const char*ca=t->ca[s].data(),*cb=t->cb[s].data();
  if(!cplx){for(long i=0;i<n;i++){if(!tr){if(a[i]>=0)y[a[i]]+=w[ca[i]]*x[i];if(b[i]>=0)y[b[i]]+=w[cb[i]]*x[i];}else{double r=0;if(a[i]>=0)r+=w[ca[i]]*x[a[i]];if(b[i]>=0)r+=w[cb[i]]*x[b[i]];y[i]=r;}}return;}
  for(long i=0;i<n;i++){for(int k=0;k<2;k++){if(!tr){if(a[i]>=0)y[2*a[i]+k]+=w[ca[i]]*x[2*i+k];if(b[i]>=0)y[2*b[i]+k]+=w[cb[i]]*x[2*i+k];}else{double r=0;if(a[i]>=0)r+=w[ca[i]]*x[2*a[i]+k];if(b[i]>=0)r+=w[cb[i]]*x[2*b[i]+k];y[2*i+k]=r;}}}}
}
