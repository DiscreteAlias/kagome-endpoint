// Independent contraction. Read original rows and optional corrections as named
// *plain* text files. Sort all active stars by their full external state.
// Evaluate the star operator via the annihilation norm plus the pair counts.
#include <bits/stdc++.h>
using namespace std;
using Z=__int128;
using Word=array<int,8>;
using Site=pair<int,int>;
using IV=array<long long,2>;
void require(bool b){if(!b)throw runtime_error("regroup invariant");}
string str(Z n){if(n<0)return "-"+str(-n);return (n>=10?str(n/10):"")+char('0'+n%10);}
const Site dir[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
Site operator+(Site a,Site b){return {a.first+b.first,a.second+b.second};}
Site operator-(Site a,Site b){return {a.first-b.first,a.second-b.second};}
int label(Site p,int j){
 require(abs(p.first)<32 && abs(p.second)<32 && j>0 && j<=66);
 return ((p.first+32)*64+p.second+32)*100+j;
}
Site pos(int t){return {t/6400-32,t/100%64-32};}
vector<Site> ends(int t){
 Site s=pos(t);if(t%100<64)return {s};
 return {s,s+dir[t%100-64]};
}
vector<pair<int,int>> wave[64];int wt[64],occ[64];
short gram[4096][4096],qu[64][64];int qr[64];
void init(){
 const int rot[][6]={{1,-1,1,-1,1,-1},{1,1,1,1,1,1},{2,1,-1,-2,-1,1},{0,1,1,0,-1,-1},{2,-1,-1,2,-1,-1},{0,1,-1,0,1,-1}};
 wave[1]={{0,1}};
 for(int k=0;k<64;k++){
  if(!k||(!(k&(k-1))&&k!=1)){
   int a=k?__builtin_ctz(k):0;
   for(int j=0;j<6;j++)if(rot[a][j])wave[k].push_back({1<<j,rot[a][j]});
  }else if(k!=1)wave[k].push_back({k,1});
  for(auto [p,c]:wave[k]){wt[k]+=c*c;occ[k]=__builtin_popcount(p);}
 }
 for(int j=0;j<64;j++)for(auto [w,c]:wave[j])for(int i:{3,4})if(w&(1<<i)){
   for(auto [r,a]:wave[0])if(r==(w^(1<<i)))qr[j]+=a*c;
 }
 // Gram for twice H_z. First 4096 rows are outputs of Q. Last rows
 // are the diagonal k(k-1) part, with weights.
 for(int face=0;face<6;face++){
  int side=(1<<face)|(1<<((face+1)%6))|(64<<face);
  vector<vector<pair<int,int>>> rows(8192);
  for(int u=0;u<4096;u++)for(auto [r,c]:wave[u%64]){
   int w=r+(u&~63);
   for(int q=w&side;q;q&=q-1)rows[w^(q&-q)].emplace_back(u,c);
   rows[4096+w].emplace_back(u,c);
  }
  if(face==3)for(int i=0;i<64;i++)for(auto [a,c]:rows[i])for(auto [b,e]:rows[i])
   if(a<64&&b<64)qu[a][b]+=c*e;
  for(int i=0;i<8192;i++){
   int k=__builtin_popcount(i&side),f=(i<4096?1:k*(k-1));
   if(f)for(auto [a,c]:rows[i])for(auto [b,e]:rows[i]){
    int z=gram[a][b]+c*e*f; require(abs(z)<30000);gram[a][b]=z;
   }
  }
 }
 for(int i=0;i<4096;i++)require(gram[0][i]==0&&gram[i][0]==0);
}
struct Piece{Word outside;int local;Site anchor;int a;};
int scale(const Word& w,int p){
 int b=1;for(int t:w)if(t&&t%100<64){p--;b*=wt[t%100];}
 require(p>=0);while(p-->0)b*=6;return b;
}
void contract(const map<Word,IV>& terms,int mult){
 vector<Piece> stars;stars.reserve(5*terms.size());
 Z D=0,M=0;int n=0;
 for(auto& [w,two]:terms){
  long long c=mult?mult*two[0]+two[1]:two[0];if(!c)continue;
  require(abs(c)<=612000000);n++;
  int q=0,b=0;
  set<Site> points,rings;
  for(int t:w)if(t){
   int j=t%100;
   q+=j<64?occ[j]-1:1;
   if(j<64) require(rings.insert(pos(t)).second);
   for(auto a:ends(t)) {points.insert(a);if(a.first<0)b++;}
  }
  require(q==1&&rings.size()<=5);
  Z g=Z(scale(w,6))*c*c;D+=g;M+=g*b;
  for(auto p:points){
   Piece out={};out.anchor={-p.first,-p.second};out.a=c;
   int h=0;
   for(int t:w)if(t){
    int j=t%100;auto v=ends(t);
    if(v[0]==p&&j<64)out.local+=j;
    else if(j>=64&&(v[0]==p||v[1]==p)){
     Site d=(v[0]==p?v[1]:v[0])-p;
     int f=find(dir,dir+6,d)-dir;require(f<6);
     out.local+=64<<f;
    }else out.outside[h++]=label(v[0]-p,j);
   }
   require(out.local>0&&out.local<4096);
   stars.push_back(out);
  }
 }
 sort(stars.begin(),stars.end(),[](const Piece&a,const Piece&b){return a.outside<b.outside;});
 map<int,Z> Y,YR; map<Site,Z> T;unsigned long long cnt=0;
 for(size_t i=0,j;i<stars.size();i=j){
  j=i+1;while(j<stars.size()&&stars[j].outside==stars[i].outside)j++;
  require(j-i<=4096);
  int ext=scale(stars[i].outside,5);
  for(size_t r=i;r<j;r++)for(size_t s=i;s<j;s++){
   auto &u=stars[r],&v=stars[s];if(u.anchor.first==0&&v.anchor.first==0&&u.local/64==v.local/64){
       require((u.local&(64<<3))==0);
       int y=qr[u.local%64]*qr[v.local%64];
       if(y)YR[v.anchor.second-u.anchor.second]+=Z(ext)*y*u.a*v.a;
       int dq=qu[u.local%64][v.local%64];
       if(dq)Y[v.anchor.second-u.anchor.second]+=Z(ext)*dq*u.a*v.a;
   }
   int k=gram[u.local][v.local];if(!k)continue;
   T[v.anchor-u.anchor]+=Z(ext)*k*u.a*v.a;cnt++;
  }
 }
 cerr<<"trial "<<mult<<" "<<n<<"\n";
 for(auto [dy,z]:Y)if(z)cerr<<"boundary "<<dy<<" "<<str(z)<<"\n";
 for(auto [dy,z]:YR)if(z)cerr<<"projected6 "<<dy<<" "<<str(z)<<"\n";
 cerr<<"nonzero star products "<<cnt<<" of "<<stars.size()<<" star records\n";
 cout<<"trial "<<mult<<" "<<n<<"\nD "<<str(D)<<"\nM "<<str(M)<<"\n";
 Z total=0;
 for(auto [s,t]:T)if(t){cout<<"shift "<<s.first<<" "<<s.second<<" "<<str(t)<<"\n";total+=t;}
 cout<<"N "<<str(total)<<endl;
}
int main(int argc,char**argv){
 require(argc==4);init();map<Word,IV> terms;
 for(int pass=0;pass<2;pass++){
  ifstream input(argv[1+pass]);require(bool(input));string line;int n=0;
  while(getline(input,line)){
   Word w={};istringstream f(line);long long a;require(bool(f>>a)&&a&&abs(a)<=1000000);
   int x,y,j,r=0;
   while(f>>x){require(bool(f>>y>>j)&&r<8);w[r++]=label({x,y},j);}
   require(f.eof()&&r>0&&pos(w[0])==Site(0,0));
   for(int k=1;k<r;k++)require(w[k]>w[k-1]);
   require(!terms[w][pass]);terms[w][pass]=a;n++;
  }
  if(pass)cout<<"corrections "<<n<<endl;
  contract(terms,pass?stoi(argv[3]):0);
 }
 return 0;
}
