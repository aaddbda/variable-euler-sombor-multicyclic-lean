// C++17. Closed-interval envelope DP on decorated cores, no floating-point comparisons.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t;
using Wide=__int128_t;
constexpr int N=35, Q=4096;
constexpr I S=1LL<<32;
using Vec=array<int,9>;
using Dif=array<int,6>;
const int ix[5][5]={{},{0,-1,0,1,2},{0,0,3,4,5},{0,1,4,6,7},{0,2,5,7,8}};
const int aa[]={1,4,9,1,1},bb[]={2,3,4,6,12};
Vec edge(int a,int b){Vec v{};assert(ix[a][b]>=0);v[ix[a][b]]=1;return v;}
Vec operator+(const Vec &a,const Vec &b){Vec c;for(int i=0;i<9;i++)c[i]=a[i]+b[i];return c;}
Dif diff(const Vec &a,const Vec &b,int sign){
 Vec v;for(int i=0;i<9;i++)v[i]=sign*(a[i]-b[i]);
 return {v[0]+2*v[5],v[1],v[2],v[4],v[7],2*v[3]+3*v[6]+4*v[8]};
}
struct H{size_t operator()(const Dif &d)const{size_t k=0;for(int x:d)k=k*1021+x;return k;}};
unordered_map<Dif,int,H> cache;
struct Bound{I lo,hi,dl,dh;};
Bound f[2*Q+1][6];
void prepare(){
 for(int j=0;j<=2*Q;j++){
  for(int i=0;i<5;i++){
   I rad=I(aa[i])*Q*Q+I(bb[i])*j*j;
   Wide A=Wide(rad)*(S/Q)*(S/Q);
   I l=sqrtl((long double)A);
   while(Wide(l)*l>A)--l;
   while(Wide(l+1)*(l+1)<=A)++l;
   I h=l+(Wide(l)*l<A);
   Wide T=Wide(bb[i])*j*(S/Q)*S;
   f[j][i]={l,h,I(T/h),I((T+l-1)/l)};
  }
  f[j][5]={j*(S/Q),j*(S/Q),S,S};
 }
}
// Positive in the open interval, nonnegative at its two endpoints.
I lower(const Dif &d,int j){
 I v=0;for(int i=0;i<6;i++)v+=d[i]*(d[i]>0?f[j][i].lo:f[j][i].hi);return v;
}
bool positive(const Dif &d,int a,int b,I x,I y){
 if(x<0||y<0)return false;
 I dl=0,dh=0;
 for(int i=0;i<6;i++){
  dl+=d[i]*(d[i]>0?f[a][i].dl:f[b][i].dh);
  dh+=d[i]*(d[i]>0?f[b][i].dh:f[a][i].dl);
 }
 if(dl>0||dh<0||x*Q+dl*(b-a)>0||y*Q-dh*(b-a)>0)return true;
 if(b==a+1)return false;
 int m=(a+b)/2;I z=lower(d,m);
 return z>0&&positive(d,a,m,x,z)&&positive(d,m,b,z,y);
}
int compare(Dif d){
 int orient=1;
 for(int x:d)if(x){if(x<0){orient=-1;for(int &u:d)u=-u;}break;}
 auto it=cache.find(d);if(it!=cache.end())return it->second*orient;
 int r=2;
 if(d!=Dif{}){
  int s=lower(d,Q)>=0?1:-1;Dif e=d;
  for(int &u:e)u*=s;
  r=positive(e,0,2*Q,lower(e,0),lower(e,2*Q))?s:0;
 }
 cache.emplace(d,r);return r==2?2:r*orient;
}
int mode;
using Bag=vector<Vec>;
using Poly=array<Bag,N+1>;
void put(Bag &v,const Vec &a){
 for(size_t i=0;i<v.size();){
  if(a==v[i])return;
  int s=compare(diff(a,v[i],mode));
  if(s==-1||s==2)return;
  if(s==1){v[i]=v.back();v.pop_back();}
  else ++i;
 }
 v.push_back(a);
}
void merge(Bag &z,const Bag &a,const Bag &b,const Vec &v={}){
 for(auto &x:a)for(auto &y:b)put(z,x+y+v);
}
Poly product(const Poly &a,const Poly &b){
 Poly out;
 for(int i=0;i<=N;i++)if(!a[i].empty())
  for(int j=0;j<=N-i;j++)if(!b[j].empty())merge(out[i+j],a[i],b[j]);
 return out;
}
Poly forest[5][4],pathDP[N+1][5][5],branch[5],trees[5];
void build(){
 for(int d=1;d<=4;d++)forest[d][0][0].push_back({});
 for(int s=1;s<=N;s++){
  for(int d=1;d<=4;d++){
   trees[d][s]=forest[d][d-1][s-1];
   if(d>=3)branch[d][s]=forest[d][d-3][s-1];
  }
  for(int d=2;d<=4;d++){
   for(int e=1;e<=4;e++)
    for(auto v:trees[e][s])put(forest[d][1][s],v+edge(d,e));
   for(int c=2;c<=d-1;c++)for(int t=1;t<s;t++)
    merge(forest[d][c][s],forest[d][c-1][s-t],forest[d][1][t]);
  }
 }
 for(int l=1;l<=N;l++)for(int x=2;x<=4;x++)for(int y=2;y<=4;y++){
  auto &p=pathDP[l][x][y];
  if(l==1){p[0].push_back(edge(x,y));continue;}
  for(int d=2;d<=4;d++)for(int u=l-2;u<N;u++){
   auto &prev=pathDP[l-1][d][y][u];if(prev.empty())continue;
   for(int v=0;u+v+1<=N;v++)merge(p[u+v+1],prev,forest[d][d-2][v],edge(x,d));
  }
 }
}
using Key=tuple<char,int,int,int>;
map<Key,Poly> agg;
ofstream output;
void emit(Key key,const Poly &r){
 auto [c,i,j,k]=key;
 for(int n=5;n<=N;n++)if(r[n].size()){
  output<<mode<<' '<<c<<' '<<i<<' '<<j<<' '<<k<<' '<<n;
  for(auto &x:r[n]){
   assert(accumulate(x.begin(),x.end(),0)==n+1);
   for(int v:x)output<<' '<<v;
  }
  output<<'\n';
 }
}
void pool(Key key,const Poly &r){
 auto &p=agg[key];for(int n=5;n<=N;n++)for(auto &x:r[n])put(p[n],x);
}
void finish(char c,int i,int j,int k,Poly &r){
 emit({c,i,j,k},r);pool({'G',0,0,0},r);pool({char(c+32),0,0,0},r);
 auto pair=[&](int p,int q){if(q<p)swap(p,q);pool({'P',p,q,0},r);pool({c=='T'?'X':'Y',p,q,0},r);};
 if(c=='T'){pair(i+j,i+k);pair(i+j,j+k);pair(i+k,j+k);}
 else pair(i,j);
 r={};
}
void solve(){
 build();
 Poly r;
 for(int i=3;i<=N;i++)for(int j=i;i+j<=N+1;j++){
  auto a=product(pathDP[i][4][4],pathDP[j][4][4]);
  for(int s=i+j-2;s<N;s++)r[s+1]=a[s];
  finish('F',i,j,0,r);
 }
 for(char c:string("TD")){
  for(int i=c=='T'?1:3;i<=N;i++)for(int j=max(i,2);i+j<N+1;j++){
   int k0=c=='T'?j:1;
   Poly start[5][5];
   for(int x=3;x<=4;x++)for(int y=3;y<=4;y++){
    auto a=product(branch[x],branch[y]);
    auto b=c=='T'?product(pathDP[i][x][y],pathDP[j][x][y]):
                       product(pathDP[i][x][x],pathDP[j][y][y]);
    start[x][y]=product(a,b);
   }
   for(int k=k0;i+j+k<=N+1;k++){
    for(int x=3;x<=4;x++)for(int y=3;y<=4;y++){
     auto p=product(start[x][y],pathDP[k][x][y]);
     for(int n=i+j+k-1;n<=N;n++)for(auto &v:p[n])put(r[n],v);
    }
    finish(c,i,j,k,r);
   }
  }
 }
 for(auto &[key,p]:agg)emit(key,p);
}
int main(int argc,char **argv){
 if(argc!=3)return 2;
 mode=atoi(argv[1]);assert(mode==1||mode==-1);
 output.open(argv[2]);prepare();solve();output.close();
 ofstream out(string(argv[2])+".cmp");
 map<Dif,int> sorted(cache.begin(),cache.end());
 for(auto &[d,r]:sorted){out<<r;for(auto x:d)out<<' '<<x;out<<'\n';}
 cerr<<"unique comparisons "<<cache.size()<<endl;
 return 0;
}
