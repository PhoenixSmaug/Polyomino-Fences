// Markov chain for uniform fixed n-ominoes: half of the steps move one cell to a random site of the perimeter (Metropolis rule, connected sets only),
// the other half cut the polyomino at a random bridge and attach the smaller part, turned by a random symmetry, at a random place.
// Usage: mc n seed sweeps(= steps/n between samples) samples burn-in(samples) outfile
// Output line: squared doubled length of the longest vector, its smallest and largest sorted angle, area of the hull, mean widths at 0,5,...,45 degrees,
// number of vertices of the front, and the front (doubled classes)
#include "fronts.h"
#include <cstdint>
#include <string>
using namespace std; typedef uint64_t U; U s[2];
inline U rn(){U a=s[0],b=s[1],r=a+b;b^=a;s[0]=((a<<24)|(a>>40))^b^(b<<16);s[1]=(b<<37)|(b>>27);return r;} inline double rd(){return (rn()>>11)*0x1p-53;} inline int ri(int k){return (int)(((unsigned __int128)rn()*k)>>64);}
int main(int c,char**v){int n=atoi(v[1]);s[0]=atoi(v[2])*0x9E3779B97F4A7C15ull+n;s[1]=0xBF58476D1CE4E5B9ull;for(int i=0;i<50;i++)rn();double sw=atof(v[3]);int K=atoi(v[4]),burn=atoi(v[5]);
 const int W=8192,MK=W-1;auto id=[&](int x,int y){return ((y&MK)<<13)|(x&MK);};int D[4]={1,-1,W,-W};const int T=W*W-1; // torus of side 8192 > n
 vector<uint8_t>occ(W*W,0),nb(W*W,0);vector<int>pos(W*W,-1),cell,per;vector<int>mark(W*W,0);int stamp=0;
 auto pa=[&](int p){pos[p]=per.size();per.push_back(p);};auto pr=[&](int p){int q=per.back();per[pos[p]]=q;pos[q]=pos[p];per.pop_back();pos[p]=-1;};
 auto addc=[&](int p){if(nb[p])pr(p);occ[p]=1;pos[p]=cell.size();cell.push_back(p);for(int d:D){int q=(p+d)&T;if(!nb[q]++&&!occ[q])pa(q);}};
 auto rem=[&](int p){int q=cell.back();cell[pos[p]]=q;pos[q]=pos[p];cell.pop_back();pos[p]=-1;occ[p]=0;if(nb[p])pa(p);for(int d:D){int r=(p+d)&T;if(!--nb[r]&&!occ[r])pr(r);}};
 {int x=4000,y=4000,k=0,r=(int)sqrt(n*2.0)+1;while((int)cell.size()<n){addc(id(x+(k/r%2?r-1-k%r:k%r),y+k/r));k++;}}
 vector<int>q[4];
 auto conn=[&](int p,int e)->bool{ // is P - p + e connected? (called with p removed and e added)
  int st[4],m=0;for(int d:D){int r=(p+d)&T;if(occ[r])st[m++]=r;} if(m<=1){return true;}
  // local test: arcs of the 8 neighbours
  int N8[8]={1,1+W,W,W-1,-1,-1-W,-W,1-W};int ar=0;bool o[8];for(int i=0;i<8;i++)o[i]=occ[(p+N8[i])&T];
  for(int i=0;i<8;i+=2)if(o[i]&&!(o[(i+1)&7]&&o[(i+2)&7]))ar++; if(ar<=1)return true;
  // interleaved searches from the m neighbours with union
  int base=stamp;stamp+=4;int fa[4]={0,1,2,3};size_t h[4]={0,0,0,0};auto f=[&](int a){while(fa[a]!=a)a=fa[a];return a;};int cl=m;
  for(int i=0;i<m;i++){q[i].clear();q[i].push_back(st[i]);mark[st[i]]=base+1+i;}
  while(true){for(int i=0;i<m;i++){int R=f(i);if(h[i]<q[i].size()){int a=q[i][h[i]++];for(int d:D){int b=(a+d)&T;if(!occ[b])continue;int k=mark[b]-base;if(k>=1&&k<=m){int S=f(k-1);if(S!=R){fa[S]=R;if(--cl==1)return true;}}else{mark[b]=base+1+i;q[i].push_back(b);}}}
     bool open=false;for(int j=0;j<m;j++)if(f(j)==f(i)&&h[j]<q[j].size())open=true;if(!open)return false;}}
 };
 // branch move: a random adjacent ordered pair; if its edge is a bridge, the smaller side B is cut off, turned by a random symmetry and
 // attached by a random cell of B to a random cell of the rest in a random direction; accepted iff the new edge is the only contact. The proposal is symmetric.
 long bt=0,ba=0,bbig=0;vector<int>nc;auto dxy=[&](int a,int b,int&x,int&y){x=((a&MK)-(b&MK)+W+W/2)%W-W/2;y=((a>>13)-(b>>13)+W+W/2)%W-W/2;};
 auto branch=[&](){bt++;int u=cell[ri(n)],d=D[ri(4)],w=(u+d)&T;if(!occ[w])return;int base=stamp;stamp+=4;
  q[0].assign(1,u);q[1].assign(1,w);mark[u]=base+1;mark[w]=base+2;size_t h[2]={0,0};int s=-1;
  while(s<0)for(int i=0;i<2&&s<0;i++){if(h[i]==q[i].size()){s=i;break;}int a=q[i][h[i]++];for(int e:D){int b=(a+e)&T;if(!occ[b]||(a==u&&b==w)||(a==w&&b==u))continue;if(mark[b]==base+1+i)continue;if(mark[b]==base+2-i)return;mark[b]=base+1+i;q[i].push_back(b);}}
  // side s is complete; the other side has n-|s| cells
  int m=q[s].size();if(2*m>n){int o=1-s;while(h[o]<q[o].size()){int a=q[o][h[o]++];for(int e:D){int b=(a+e)&T;if(!occ[b]||(a==u&&b==w)||(a==w&&b==u)||mark[b]==base+1+o)continue;mark[b]=base+1+o;q[o].push_back(b);}}s=o;m=q[s].size();}
  else if(2*m==n)return; // avoid the tie
  vector<int>&B=q[s];int tag=base+1+s,v2=B[ri(m)],u2;do u2=cell[ri(n)];while(mark[u2]==tag);int e2=D[ri(4)],t=(u2+e2)&T,r=ri(8);
  nc.clear();int con=0;for(int b:B){int x,y;dxy(b,v2,x,y);if(r&4)swap(x,y);if(r&1)x=-x;if(r&2)y=-y;int z=(((t>>13)+y)&MK)*W+(((t&MK)+x)&MK);if(occ[z]&&mark[z]!=tag)return;for(int e:D){int g=(z+e)&T;if(occ[g]&&mark[g]!=tag&&++con>1)return;}nc.push_back(z);}
  vector<int>old=B;for(int b:old)rem(b);for(int z:nc)addc(z);ba++;if(10*m>n)bbig++;};
 FILE*out=fopen(v[6],"w");Front F;vector<V2>H,Q;long acc=0,tot=0;
 for(int t=0;t<K+burn;t++){long ns=(long)(sw*n);for(long i=0;i<ns;i++){tot++;if(stamp>2000000000){fill(mark.begin(),mark.end(),0);stamp=0;}
   if(rn()>>63){branch();continue;}
   int p=cell[ri(n)],e=per[ri(per.size())];int t0=per.size();
   rem(p); if(!nb[e]){addc(p);continue;} addc(e); // e must touch the rest
   int t1=per.size(); if((t1>t0&&rd()*t1>=t0)||!conn(p,e)){rem(e);addc(p);continue;} acc++;}
  if(t<burn)continue;
  int p0=cell[0];Q.clear();for(int p:cell){int x=((p&MK)-(p0&MK)+W+W/2)%W,y=((p>>13)-(p0>>13)+W+W/2)%W;Q.push_back({x,y});}
  hull(Q,H);vector<V2>P;for(auto z:H){int x=2*z.first,y=2*z.second;P.push_back({x+1,y});P.push_back({x-1,y});P.push_back({x,y+1});P.push_back({x,y-1});} // midpoints of the edges of extreme cells contain all extreme midpoints
  // twice the area of the hull of the midpoints; widths averaged over the eight symmetries at 0,5,...,45 degrees
  F.run(P);long ar=0;for(size_t i=0;i<F.H.size();i++){V2 a=F.H[i],b=F.H[(i+1)%F.H.size()];ar+=(long)a.first*b.second-(long)a.second*b.first;}
  fprintf(out,"%ld %.6f %.6f %.3f",F.l2,F.tlo,F.thi,labs(ar)/8.0);
  for(int g=0;g<10;g++){double s=0,th=g*M_PI/36;for(int r=0;r<4;r++){double u=r<2?cos(th):sin(th),w=r<2?sin(th):cos(th);if(r&1)w=-w;double lo=1e18,hi=-1e18;for(auto z:F.H){double h=u*z.first+w*z.second;lo=min(lo,h);hi=max(hi,h);}s+=(hi-lo)/8;}fprintf(out," %.4f",s);}
  fprintf(out," %zu",F.F.size());for(auto z:F.F)fprintf(out," %d %d",z.first,z.second);fprintf(out,"\n");}
 fclose(out);printf("n=%d seed=%s samples=%d acc=%.3f branch=%.4f big=%.2e\n",n,v[2],K,(double)acc/(tot-bt),(double)ba/bt,(double)bbig/bt);}
