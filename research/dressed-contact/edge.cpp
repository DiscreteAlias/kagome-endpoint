// One-packet contractions by horizontal extent and separation of leftmost marks.
// Adapted from ../expanded-packet/group.cpp with the same local action.
// Adapted from research/corrected-packets/regroup.cpp, DiscreteAlias/kagome-endpoint 428edd2.
#include <bits/stdc++.h>
using namespace std;
using Z=__int128;
using Word=array<int,8>;
using Site=pair<int,int>;
void require(bool b){if(!b)throw runtime_error("regroup invariant");}
void add(Z &dest,Z value){require(!__builtin_add_overflow(dest,value,&dest));}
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
short gram[4096][4096];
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
  for(int i=0;i<8192;i++){
   int k=__builtin_popcount(i&side),f=(i<4096?1:k*(k-1));
   if(f)for(auto [a,c]:rows[i])for(auto [b,e]:rows[i]){
    int z=gram[a][b]+c*e*f; require(abs(z)<30000);gram[a][b]=z;
   }
  }
 }
 for(int i=0;i<4096;i++)require(gram[0][i]==0&&gram[i][0]==0);
}
struct Piece{Word outside;int local;Site anchor;int a;int count;int width;};
int scale(const Word& w,int p){
 int b=1;for(int t:w)if(t&&t%100<64){p--;b*=wt[t%100];}
 require(p>=0);while(p-->0)b*=6;return b;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();map<Word,int> terms;
 string line;
 while(getline(cin,line)){
   Word w={};istringstream f(line);long long a;require(bool(f>>a)&&a&&abs(a)<=150000000);
   int x,y,j,r=0;
   while(f>>x){require(bool(f>>y>>j)&&r<8);w[r++]=label({x,y},j);}
   require(f.eof()&&r>0&&pos(w[0])==Site(0,0));
   for(int k=1;k<r;k++)require(w[k]>w[k-1]);
   require(terms.emplace(w,int(a)).second);
 }
 vector<Piece> stars;stars.reserve(5*terms.size());
 map<array<int,2>,Z> norms;int n=0;
 for(auto& [w,c]:terms){
  n++;
  int q=0;
  set<Site> points,rings;
  for(int t:w)if(t){
   int j=t%100;
   q+=j<64?occ[j]-1:1;
   if(j<64) require(rings.insert(pos(t)).second);
   for(auto a:ends(t)) points.insert(a);
  }
  require(q==1&&rings.size()<=5);
  int count=points.size();require(count>=1&&count<=7);
  for(auto t:points)require(max({abs(t.first),abs(t.second),abs(t.first+t.second)})<=12);
  int width=points.rbegin()->first-points.begin()->first;
  norms[{count,width}]+=Z(scale(w,6))*c*c;
  for(auto p:points){
   Piece out={};out.anchor=*points.begin()-p;out.width=width;out.a=c;out.count=count;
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

 terms.clear();
 map<array<int,6>,Z> table;
 for(size_t i=0,j;i<stars.size();i=j){
  j=i+1;while(j<stars.size()&&stars[j].outside==stars[i].outside)j++;
  require(j-i<=4096);
  int ext=scale(stars[i].outside,5);
  for(size_t r=i;r<j;r++)for(size_t s=i;s<j;s++){
   auto &u=stars[r],&v=stars[s];
   int k=gram[u.local][v.local];if(!k)continue;
   Site d=v.anchor-u.anchor;
   add(table[{u.count,v.count,u.width,v.width,d.first,d.second}],Z(ext)*k*u.a*v.a);
  }
 }
 cout<<"rows "<<n<<"\n";
 for(auto [m,z]:norms)cout<<"D "<<m[0]<<" "<<m[1]<<" "<<str(z)<<"\n";
 for(auto [t,z]:table)if(z){
   cout<<"N";for(auto j:t)cout<<" "<<j;cout<<" "<<str(z)<<"\n";
 }
 return 0;
}
