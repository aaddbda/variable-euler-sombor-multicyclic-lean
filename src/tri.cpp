// Exact unrestricted probe for excess two (cyclomatic number three).
#define main bicyclic_main
#include "front.cpp"
#undef main
int sizeK,degK[4],quota[4],mult[4][4],countK=0;
Poly paths[5][5][3],out3;
void contribute(int i){
 if(i<sizeK){
  for(degK[i]=quota[i];degK[i]<=4;degK[i]++)contribute(i+1);
  return;
 }
 Poly a;a[0].push_back({});
 for(int x=0;x<sizeK;x++){
  if(quota[x]==4){
   Poly unit;unit[1].push_back({});a=product(a,unit);
  }else a=product(a,branch[degK[x]]);
  for(int y=x;y<sizeK;y++)for(int k=0;k<mult[x][y];k++){
   int l=x==y?3:k?2:1;
   a=product(a,paths[degK[x]][degK[y]][l-1]);
  }
 }
 for(int n=6;n<=24;n++)for(auto &v:a[n])put(out3[n],v);
}
void gen(int i,int j,int *r){
 if(i==sizeK){
  int m=1;
  for(int k=0;k<sizeK;k++)for(int x=0;x<sizeK;x++)if((m>>x)&1)
    for(int y=0;y<sizeK;y++)if(mult[min(x,y)][max(x,y)])m|=1<<y;
  if(m==(1<<sizeK)-1){countK++;contribute(0);}return;
 }
 if(j==sizeK){if(!r[i])gen(i+1,i+1,r);return;}
 int cap=i==j?r[i]/2:min(r[i],r[j]);
 for(int k=0;k<=cap;k++){
  mult[i][j]=k;r[i]-=k;r[j]-=k;gen(i,j+1,r);r[i]+=k;r[j]+=k;
 }
}
int main(int argc,char **argv){
 if(argc!=3)return 2;
 mode=atoi(argv[1]);prepare();build();
 for(int x=3;x<=4;x++)for(int y=3;y<=4;y++)
  for(int l=1;l<=3;l++)for(int k=l;k<=24;k++)
   for(int t=k-1;t<=24;t++)for(auto &v:pathDP[k][x][y][t])put(paths[x][y][l-1][t],v);
 for(sizeK=2;sizeK<=4;sizeK++){
  int r[4];for(int i=0;i<sizeK;i++)r[i]=quota[i]=i<4-sizeK?4:3;
  gen(0,0,r);
 }
 cerr<<"connected labeled kernels "<<countK<<endl;
 output.open(argv[2]);
 for(int n=6;n<=24;n++){
  output<<mode<<" R 0 0 0 "<<n;
  for(auto &v:out3[n]){assert(accumulate(v.begin(),v.end(),0)==n+2);for(int x:v)output<<' '<<x;}
  output<<"\n";
 }
 ofstream out(string(argv[2])+".cmp");
 map<Dif,int> sorted(cache.begin(),cache.end());
 for(auto &[d,r]:sorted){out<<r;for(auto x:d)out<<' '<<x;out<<'\n';}
}
