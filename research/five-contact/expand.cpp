// Contraction of a departing outer column with one dressed width-one state.
#include "modes.h"

const I v[]={0,100000000,100016688,100128684,100485952,101818062,104988830,109963208};
using Pt=pair<int,int>;
using Mode=tuple<int,int,int>;
using Row=vector<Mode>;
using Wide=__int128;
struct Payload{int m; I mass; map<int,I> wave;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare(); string line;
 map<Row,Payload> out;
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
   if(points.begin()->first!=ax+1||points.size()>4)continue;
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
   int base=points.begin()->second,m=points.size();
   for(auto a:action[p][old][1])if(!a.bridge){
     check(a.mode!=0&&12%W[a.mode]==0);
     Row r=other;
     r.emplace_back(ax+1,l,a.mode);
     sort(r.begin(),r.end());
     I mass=46656; int count=0;
     for(auto &[i,h,b]:r){
       check(i==ax+1);i=0;h-=base;
       if(b<64){++count;check(mass%6==0);mass=(mass/6)*W[b];}
     }
     check(count<=6);
     auto &z=out[r];z.m=m;z.mass=mass;
     Wide num=Wide(amp)*v[m+1]*a.dot*(12/W[a.mode]);
     Wide total=Wide(z.wave[base-ay])+num;
     check(-Wide(LLONG_MAX)<total&&total<LLONG_MAX);z.wave[base-ay]=I(total);
   }
 }
 check(lines==2475348);
 // Identify the two-particle singleton. Each output is listed once.
 check(out.count(Row{{0,0,1},{0,1,3},{0,2,9}})==1);
 for(auto &[w,P]:out){
    if(w==Row{{0,0,1},{0,1,3},{0,2,9}})check(P.m==3&&P.mass==216&&P.wave.at(-2)==-29026774038528LL);
    if(P.m==1)check(w.size()==1&&popu[get<2>(w[0])]==2);
    cout<<P.m<<" "<<(P.m==1?get<2>(w[0]):0)<<" "<<P.mass;
    for(auto [y,a]:P.wave)cout<<" "<<y<<" "<<a;
    cout<<"\n";
 }
}
