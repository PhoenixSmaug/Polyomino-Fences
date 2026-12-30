// conv n d N fence.txt|fence.bin out.txt cuts.txt: (untrusted) converts a fence into the placements that ComputeArr.lean reads:
// one record of 11 letters per piece, in the order of leavesN; cuts.txt = the arguments `cuts` for N parallel parts.
// fence.txt: lines "piece x y"; fence.bin: output of ../large-n/src/realize.cpp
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
static int T=8;
template<class F> void par(size_t n,F f){ atomic<size_t> x{0}; vector<thread> t; for(int i=0;i<T;i++) t.emplace_back([&]{ for(size_t a;(a=x.fetch_add(1))<n;) f(a); }); for(auto&u:t)u.join(); }
int main(int c,char**a){ int n=atoi(a[1]),d=atoi(a[2]),N=atoi(a[3]); if(getenv("J"))T=atoi(getenv("J"));
  // fence: cells of piece p at xy[n p ..]
  vector<array<int,2>> xy; FILE*f=fopen(a[4],"rb"); if(!f)return 1; int mx=1<<30,my=1<<30;
  if(strstr(a[4],".bin")){ int b[2]; while(fread(b,4,2,f)==2) xy.push_back({b[0],b[1]}); }
  else { vector<int> cnt; int p,x,y; while(fscanf(f,"%d %d %d",&p,&x,&y)==3){ if((size_t)p>=cnt.size()){cnt.resize(p+1,0); xy.resize((size_t)(p+1)*n);} if(cnt[p]>=n)return 2; xy[(size_t)p*n+cnt[p]++]={x,y}; } }
  fclose(f); size_t P=xy.size()/n; for(auto&q:xy){mx=min(mx,q[0]);my=min(my,q[1]);} fprintf(stderr,"%zu pieces\n",P);
  vector<K> anc{0}; for(int m=1;m<n-d;m++){ vector<K> r; for(K k:anc) for(K q:children(m,k)) r.push_back(q); sort(r.begin(),r.end()); r.erase(unique(r.begin(),r.end()),r.end()); anc=r; }
  vector<vector<K>> lv(anc.size()); par(anc.size(),[&](size_t i){leaves(d,n-d,anc[i],lv[i]);});
  vector<size_t> st{0}; for(auto&v:lv)st.push_back(st.back()+v.size()); fprintf(stderr,"%zu ancestors, %zu leaves\n",anc.size(),st.back());
  vector<pair<K,unsigned>> key(P); par(P,[&](size_t p){ V v; for(int i=0;i<n;i++)v.push_back({xy[p*n+i][0]-xy[p*n][0],xy[p*n+i][1]-xy[p*n][1]}); key[p]={canon(v),(unsigned)p}; }); sort(key.begin(),key.end());
  string out(st.back()*11,'0'); atomic<int> bad{0};
  par(anc.size(),[&](size_t i){ for(size_t j=0;j<lv[i].size();j++){ K k=lv[i][j]; auto it=lower_bound(key.begin(),key.end(),make_pair(k,0u)); if(it==key.end()||it->first!=k){bad++;continue;} size_t p=it->second;
    V L=dec(n,k),G(n); for(int q=0;q<n;q++)G[q]=xy[p*n+q]; sort(G.begin(),G.end()); bool ok=false;
    for(int g=0;g<8&&!ok;g++){ V w(n); for(int q=0;q<n;q++)w[q]=sy(g,L[q]); sort(w.begin(),w.end()); int tx=G[0][0]-w[0][0],ty=G[0][1]-w[0][1]; bool e=true; for(int q=0;q<n;q++) if(w[q][0]+tx!=G[q][0]||w[q][1]+ty!=G[q][1]){e=false;break;} if(!e)continue; ok=true;
      tx+=32-mx; ty+=32-my; char*o=&out[(st[i]+j)*11]; o[0]=48+g; for(int z=4;z>=0;z--){o[1+z]=48+(tx&63);tx>>=6;o[6+z]=48+(ty&63);ty>>=6;} } if(!ok)bad++; } });
  if(bad){fprintf(stderr,"BAD %d\n",(int)bad);return 3;}
  f=fopen(a[5],"wb"); fwrite(out.data(),1,out.size(),f); fclose(f);
  f=fopen(a[6],"w"); size_t prev=0,pj=0; string s="["; for(size_t i=1;i<=anc.size();i++) if(i<anc.size()&&st[i]*N>=st.back()*(size_t)(pj+1)){ s+=(pj?", (":"(")+to_string(i-prev)+", "+to_string(st[prev])+")"; prev=i;pj++; } 
  // the last part is the rest of the list: chunk gives it the number 0, so an empty rest is needed
  s+=(pj?", (":"(")+to_string(anc.size()-prev)+", "+to_string(st[prev])+")"; fprintf(f,"%s]\n",s.c_str()); fclose(f); fprintf(stderr,"written\n"); }
