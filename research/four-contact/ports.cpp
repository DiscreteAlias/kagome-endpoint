// Departing column in the four-mark test. Adapted from ../dressed-contact/depart.cpp.
#include "core.h"

const I v[]={0,100000000,100016688,100128684,100485952,101818062,104988830,109963208};
using Pt=pair<int,int>;
using Mode=tuple<int,int,int>;
using Row=vector<Mode>;

int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare(); string line;
 map<Row,map<int,array<Z,2>>> out;
 int lines=0;
 while(getline(cin,line)){
   ++lines;
   istringstream f(line);int x,y,j,amp;
   check(bool(f>>amp)&&amp&&abs(amp)<=150000000);
   Row row;
   set<Pt> points;
   while(f>>x){
     check(bool(f>>y>>j)&&j>=1&&j<=66&&0<=x&&x<=7&&abs(y)<=15);
     row.emplace_back(x,y,j);
     points.emplace(x,y);
     if(j>=64)points.emplace(x+dx[j-64],y+dy[j-64]);
   }
   check(f.eof()&&!points.empty()&&points.size()<=7);
   auto [ax,ay]=*points.begin();
   if(points.rbegin()->first!=ax+1)continue;
   points.erase(points.begin());
   if(points.begin()->first!=ax+1||points.size()>3)continue;
   // The only mark in the outer column must be a reference ring
   // with exactly one occupied bridge to the surviving column.
   int c=0,p=-1,l=0;Row rest;
   for(auto [i,h,b]:row){
     if(b<64){
       if(i==ax)c=2;
       rest.emplace_back(i,h,b);
     }else if(b==65) {
       check(i==ax+1);
       rest.emplace_back(i,h,b);
     }else{
       ++c;p=b==64?3:2;l=h;
     }
   }
   if(c!=1||p<0)continue;
   int old=0; Row other;
   for(auto [i,h,b]:rest){
     if(i==ax+1&&h==l&&b<64)old=b;
     else other.emplace_back(i,h,b);
   }
   check(l+dy[p]==ay&&dx[p]==-1);
   int m=points.size();
   int b=0;Row outside;
   for(auto [i,h,j]:other){
     check(i==ax+1);
     if(j==65&&(h==l||h==l-1))b|=h==l?2:16;
     else outside.emplace_back(0,h-l,j);
   }
   for(auto a:action[p][old][1])if(!a.bridge){
      check(a.mode!=0);
      Z z=Z(amp)*v[m+1]*a.dot;
      out[outside][64*b+a.mode][p-2]+=z;
   }
 }
 check(lines==2475348);
 for(auto &[r,w]:out){
    map<int,int> occ; set<int> explicit_rings;
    int mass=7776;
    for(auto [x,y,j]:r){
       if(j<64){
         check(mass%6==0);mass=mass/6*W[j];occ[y]+=popu[j];explicit_rings.insert(y);
       }else{
         check(j==65);
         occ[y]++;occ[y+1]++;
       }
    }
    // An implicit alternating ring at a remaining bridge carries one particle.
    for(auto &[y,a]:occ)if(!explicit_rings.count(y))++a;
    int F=0,G=0;
    check(!occ.count(0)&&occ.size()<=2);
    for(int h:{1,4})if(occ.count(dy[h])){
       F|=1<<h;
       if(occ.at(dy[h])>=2)G|=1<<h;
    }
    int n=-1;
    for(auto [t,a]:w){
       int j=popu[t%64]+__builtin_popcount(t/64);
       if(n<0)n=j;
       check(n==j);
    }
    cout<<n<<" "<<occ.size()<<" "<<F<<" "<<G<<" "<<mass;
    for(auto [t,a]:w){
       cout<<" "<<t<<" ";print(a[0]);cout<<" ";print(a[1]);
    }
    cout<<"\n";
 }
}
