// pass n d N out-dir: (untrusted) the same pass over the pieces as BigData.part in ComputeTree.lean, in N parts, each started with the empty state.
// Input tmp/par{n}.txt (gen/genbig.py), output as gen/Parts.lean: out-dir/cuts.txt, out-dir/{i}.txt. Lean checks every part again (`partOK`).
#include <map>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <atomic>
#include <vector>
using namespace std;
typedef unsigned __int128 K; typedef array<int,2> C; typedef vector<C> V;
static C sy(int g, C c){ if(g&4) swap(c[0],c[1]); if(g&2) c[0]=-c[0]; if(g&1) c[1]=-c[1]; return c; }
static K norm(const V&v){ int mx=1e9,my=1e9; for(auto&c:v){mx=min(mx,c[0]);my=min(my,c[1]);} unsigned char a[24]; int n=v.size(); for(int i=0;i<n;i++)a[i]=(v[i][0]-mx)*16+v[i][1]-my; sort(a,a+n); K k=0; for(int i=0;i<n;i++)k=k*256+a[i]; return k; }
static K canon(const V&v){ K b=0; V w(v.size()); for(int g=0;g<8;g++){ for(size_t i=0;i<v.size();i++)w[i]=sy(g,v[i]); K k=norm(w); if(!g||k<b)b=k; } return b; }
static V dec(int n,K k){ V v; for(int i=0;i<n;i++){ int d=(int)(k%256); v.push_back({d/16,d%16}); k/=256; } return v; }
static bool adj(C a,C b){ return abs(a[0]-b[0])+abs(a[1]-b[1])==1; }
static bool conn(const V&v){ int n=v.size(); unsigned seen=1; vector<int> q{0}; for(size_t i=0;i<q.size();i++) for(int j=0;j<n;j++) if(!(seen>>j&1)&&adj(v[q[i]],v[j])){seen|=1u<<j;q.push_back(j);} return (int)q.size()==n; }
static K parent(int m,K k){ V v=dec(m,k); for(int i=0;i<m;i++){ V w=v; w.erase(w.begin()+i); if(conn(w)) return canon(w);} abort(); }
static vector<K> children(int m,K k){ V L=dec(m,k),nb; vector<K> r; for(auto&c:L) for(int s=0;s<4;s++){ C e={c[0]+(s==0)-(s==1),c[1]+(s==2)-(s==3)}; if(find(L.begin(),L.end(),e)==L.end()&&find(nb.begin(),nb.end(),e)==nb.end()) nb.push_back(e);} 
  for(auto&c:nb){ V w=L; w.push_back(c); r.push_back(canon(w)); } sort(r.rbegin(),r.rend()); r.erase(unique(r.begin(),r.end()),r.end()); return r; }
static void leaves(int d,int m,K k,vector<K>&out){ if(!d){out.push_back(k);return;} for(K c:children(m,k)) if(parent(m+1,c)==k) leaves(d-1,m+1,c,out); }

typedef __int128 I; struct Tu{int a,c,D,B,d;};
static int n; static vector<array<int,3>> L; static I H,mu,lam1,lam2,dropp; static vector<I> outer_; static vector<vector<long long>> G;
static I rd(FILE*f){ char b[64]; if(fscanf(f,"%60s",b)!=1)abort(); I v=0; bool m=b[0]=='-'; for(char*p=b+m;*p;p++)v=v*10+(*p-'0'); return m?-v:v; }
static string sh(I v){ if(!v)return "0"; bool m=v<0; if(m)v=-v; string s; while(v){s+=char('0'+(int)(v%10));v/=10;} if(m)s+='-'; reverse(s.begin(),s.end()); return s; }
struct Dart{int x,y,k; bool operator==(const Dart&o)const{return x==o.x&&y==o.y&&k==o.k;}};
static void opts(const V&cells,map<array<int,4>,int>&M){
  bool g[22][22]={}; auto in=[&](int x,int y){return x>=-2&&y>=-2&&x<20&&y<20&&g[x+2][y+2];}; for(auto&c:cells)g[c[0]+2][c[1]+2]=1;
  auto quad=[&](int x,int y,int k){ k&=3; if(k==1||k==2)x--; if(k>=2)y--; return in(x,y); };
  auto dest=[](Dart d){ if(d.k==0)d.x++; else if(d.k==1)d.y++; else if(d.k==2)d.x--; else d.y--; return d; };
  auto nxt=[&](Dart d){ Dart v=dest(d); if(quad(v.x,v.y,d.k+3)){ v.k=quad(v.x,v.y,d.k)?(d.k+1)&3:d.k; } else v.k=(d.k+3)&3; return v; };
  vector<Dart> bd; for(auto&c:cells){ int x=c[0],y=c[1]; for(Dart d:{Dart{x,y,1},Dart{x,y+1,0},Dart{x+1,y+1,3},Dart{x+1,y,2}}) if(!quad(d.x,d.y,d.k)) bd.push_back(d); }
  bool seen[22][22][4]={}; for(auto&s:bd){ if(seen[s.x+1][s.y+1][s.k])continue; vector<Dart> o; Dart c=s; do{ o.push_back(c); seen[c.x+1][c.y+1][c.k]=1; c=nxt(c);}while(!(c==s)); int m=o.size();
    for(int i=0;i<m;i++){ Dart a=o[i],e=dest(a); int mx=a.x+e.x,my=a.y+e.y,s0=e.x+e.y,D=2,rx=2*e.x-mx,ry=2*e.y-my,cr=0; Dart cur=a;
      for(int j=1;j<m;j++){ Dart b=o[(i+j)%m],f=dest(b); int vx=b.x+f.x-mx,vy=b.y+f.y-my; D+=b.k==cur.k?0:b.k==((cur.k+1)&3)?1:-1; int d=cr+rx*vy-ry*vx,p=abs(vx),q=abs(vy); if(q>p)swap(p,q);
        array<int,4> key{p,q,D,abs(b.x+b.y-s0)%2}; auto it=M.try_emplace(key,d); if(!it.second&&it.first->second<d)it.first->second=d;
        int r2=2*f.x-mx,r3=2*f.y-my; cr+=rx*r3-ry*r2; rx=r2; ry=r3; cur=b; } } } }
struct Ac{ map<vector<int>,int> ix; vector<pair<long long,vector<int>>> tys; I dd=0,gmax=0; vector<I> out; };
static void add(Ac&A,K k){ V c=dec(n,k),r; for(auto&e:c)r.push_back({e[1],e[0]}); map<array<int,4>,int> M; M[{0,0,0,0}]=0; opts(c,M); opts(r,M);
  vector<Tu> t; for(auto i=M.rbegin();i!=M.rend();++i)t.push_back({i->first[0],i->first[1],i->first[2],i->first[3],i->second});
  size_t m=t.size(); vector<I> g(m),y(m); I b1=0,b2=0,gm=0; for(size_t i=0;i<m;i++){ g[i]=G[t[i].a][t[i].c]; y[i]=8*H*(t[i].d-mu*t[i].D); I s1=lam1*g[i]+y[i],s2=lam2*g[i]+y[i]; if(!i||s1>b1)b1=s1; if(!i||s2>b2)b2=s2; if(!i||g[i]>gm)gm=g[i]; }
  // options that attain the best score at one end: the comparison uses their scores at both ends (first maximum in the list)
  size_t i1=0,i2=0; for(size_t i=0;i<m;i++){ if(lam1*g[i]+y[i]>lam1*g[i1]+y[i1])i1=i; if(lam2*g[i]+y[i]>lam2*g[i2]+y[i2])i2=i; }
  auto beats=[&](size_t b,size_t o){ return dropp<lam1*(g[b]-g[o])+y[b]-y[o]&&dropp<lam2*(g[b]-g[o])+y[b]-y[o]; };
  vector<int> v; int base=0; bool first=true; for(size_t i=0;i<m;i++) if(!beats(i1,i)&&!beats(i2,i)){ if(first){base=t[i].d;first=false;} v.insert(v.end(),{t[i].a,t[i].c,t[i].D,t[i].B,t[i].d-base}); }
  auto it=A.ix.try_emplace(v,(int)A.tys.size()); if(it.second)A.tys.push_back({0,v}); A.tys[it.first->second].first++; A.dd+=base; A.gmax+=gm;
  for(size_t q=0;q<outer_.size();q++){ I b=0; for(size_t i=0;i<m;i++){ I s=outer_[q]*g[i]+y[i]; if(!i||s>b)b=s; } A.out[q]+=b; } }
static long long cnt(int d,int m,K k){ if(!d)return 1; long long s=0; for(K c:children(m,k)) if(parent(m+1,c)==k) s+=cnt(d-1,m+1,c); return s; }
static void walk(int d,int m,K k,Ac&A){ if(!d){add(A,k);return;} for(K c:children(m,k)) if(parent(m+1,c)==k) walk(d-1,m+1,c,A); }
template<class F> void par(int T,size_t n,F f){ atomic<size_t> x{0}; vector<thread> t; for(int i=0;i<T;i++) t.emplace_back([&]{ for(size_t a;(a=x.fetch_add(1))<n;) f(a); }); for(auto&u:t)u.join(); }
int main(int,char**a){ n=atoi(a[1]); int d=atoi(a[2]),N=atoi(a[3]),T=getenv("J")?atoi(getenv("J")):8; string dir=a[4];
  FILE*f=fopen(("tmp/par"+to_string(n)+".txt").c_str(),"r"); int l=(int)rd(f); for(int i=0;i<l;i++){int x=(int)rd(f),y=(int)rd(f),z=(int)rd(f);L.push_back({x,y,z});} H=rd(f);mu=rd(f);lam1=rd(f);lam2=rd(f);dropp=rd(f); int q=(int)rd(f); while(q--)outer_.push_back(rd(f)); fclose(f);
  G.assign(2*n+8,{}); for(int p=0;p<2*n+8;p++)for(int c=0;c<=p;c++){ long long s=0; for(auto&w:L)s+=(long long)w[2]*max((long long)p*(w[0]+w[1]),(long long)(p+c)*w[0]); G[p].push_back(s); }
  vector<K> anc{0}; for(int m=1;m<n-d;m++){ vector<K> r; for(K k:anc) for(K q:children(m,k)) r.push_back(q); sort(r.begin(),r.end()); r.erase(unique(r.begin(),r.end()),r.end()); anc=r; }
  vector<long long> w(anc.size()); par(T,anc.size(),[&](size_t i){w[i]=cnt(d>3?d-3:d,n-d,anc[i]);}); long long tot=0,s=0; for(auto x:w)tot+=x;
  vector<size_t> cut{0}; for(size_t i=0;i<w.size();i++){ s+=w[i]; if(s*N>=tot*(long long)cut.size()&&(int)cut.size()<N&&i+1<w.size())cut.push_back(i+1); } cut.push_back(anc.size());
  f=fopen((dir+"/cuts.txt").c_str(),"w"); for(auto x:cut)fprintf(f,"%zu ",x); fprintf(f,"\n"); fclose(f);
  par(T,cut.size()-1,[&](size_t i){ Ac A; A.out.assign(outer_.size(),0); for(size_t j=cut[i];j<cut[i+1];j++)walk(d,n-d,anc[j],A);
    FILE*f=fopen((dir+"/"+to_string(i)+".txt").c_str(),"w"); fprintf(f,"%s\n%s\n",sh(A.dd).c_str(),sh(A.gmax).c_str()); for(size_t j=0;j<A.out.size();j++)fprintf(f,"%s%s",j?" ":"",sh(A.out[j]).c_str()); fprintf(f,"\n");
    for(auto&t:A.tys){ fprintf(f,"%lld",t.first); for(int x:t.second)fprintf(f," %d",x); fprintf(f,"\n"); } fclose(f); });
  printf("%zu ancestors, %zu parts\n",anc.size(),cut.size()-1); }
