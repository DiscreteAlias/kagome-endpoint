// Integer contact trial at excess two, through two and through three marks.
// Each site stores its axial position, a ring mode and a six-bit bridge mask.
// An unmarked site has zero mask and the alternating one-particle mode.
// Basis conventions as in research/expanded-packet/scatter.cpp.
#include <bits/stdc++.h>
using namespace std;
using i8=int8_t;
constexpr int dx[6]={1,0,-1,-1,0,1},dy[6]={0,1,1,0,-1,-1};
#define ck(test) do{if(!(test)){cerr<<"ERROR "<<__FILE__<<":"<<__LINE__<<" "<<#test<<endl;abort();}}while(0)
int pop(int a){return __builtin_popcount(a);}
struct Site{i8 x,y,j,b; bool operator<(Site s)const{return tie(x,y)<tie(s.x,s.y);}};
using Word=array<Site,3>;
static_assert(sizeof(Word)==12);
struct Hash{size_t operator()(const Word&w)const{
 uint64_t h=0;
 for(int i=0;i<3;i++){uint32_t t;memcpy(&t,&w[i],4);h=(h^t)*0x9e3779b97f4a7c15ull;}
 return h^(h>>31);
}};
struct Eq{bool operator()(const Word&a,const Word&b)const{return !memcmp(&a,&b,sizeof a);}};

struct Act{int mode,b,dot;};
vector<Act> act[6][64][2];
int A[64][64],W[64],N[64];

void init(){
 // Rotate neither local ring labels nor the reference. At side h, h,h+1 are the active sites.
 int V[][6]={{1,-1,1,-1,1,-1},{1,1,1,1,1,1},{2,1,-1,-2,-1,1},
       {0,1,1,0,-1,-1},{2,-1,-1,2,-1,-1},{0,1,-1,0,1,-1}};
 for(int j=0;j<6;++j)for(int m=0;m<6;++m)A[j?1<<j:0][1<<m]=V[j][m];
 A[1][0]=1;
 for(int m=0;m<64;++m)if(pop(m)>1)A[m][m]=1;
 for(int j=0;j<64;++j){
   for(int m=0;m<64;++m)if(A[j][m]){W[j]+=A[j][m]*A[j][m];N[j]=pop(m);}
   ck(W[j]>0&&W[j]<=12);
   for(int k=0;k<j;++k){int z=0;for(int m=0;m<64;++m)z+=A[j][m]*A[k][m];ck(z==0);}
 }
 for(int h=0;h<6;++h)for(int j=0;j<64;++j)for(int b=0;b<2;++b){
   int pair=(1<<h)|(1<<((h+1)%6))|64,out[128]={};
   for(int m=0;m<64;++m)if(int v=A[j][m]){
      int x=m+64*b,n=pop(x&pair);
      out[x]+=v*n*n;
      if(n==1||n==2)for(int t=1;t<=64;t*=2)if(x&pair&t)
       for(int u=1;u<=64;u*=2)if((pair&u)&&!(x&u))out[x^t^u]+=v;
   }
   for(int l=0;l<64;++l)for(int c=0;c<2;++c){
      int dot=0;for(int m=0;m<64;++m)dot+=A[l][m]*out[m+64*c];
      if(dot){ck((j||b)&&(l||c)&&N[j]+b==N[l]+c&&abs(dot)<=108);act[h][j][b].push_back({l,c,dot});}
   }
 }
}
int len(const Word&w){int n=0;while(n<3&&(w[n].j||w[n].b))++n;return n;}
int findxy(const Word&w,int n,int x,int y){
  for(int i=0;i<n;++i)if(w[i].x==x&&w[i].y==y)return i;
  return n;
}
void sort_sites(Word&w,int n){
  ck(n>=1&&n<=3);
  for(int i=1;i<n;++i)for(int k=i;k>0&&w[k]<w[k-1];--k)swap(w[k],w[k-1]);
}
vector<Word> words;
// Generate all local images, with incoming shifts and zero cancellations handled first.
template<class F>
inline void apply(const Word&w,int weight,F f){
 int n=len(w),diag=0;
 for(int i=0;i<n;i++){
   Site s=w[i];
   int factor=weight/W[s.j],totals[64]={};
   uint64_t used=0;
   for(int h=0;h<6;h++){
      const int bb=(s.b>>h)&1;
      if(!bb&&!s.j)continue;
      for(auto a:act[h][s.j][bb]){
         if(a.b==bb){
            totals[a.mode]+=a.dot;
            used|=1ull<<a.mode;
            continue;
         }
         int x=s.x+dx[h],y=s.y+dy[h],l=findxy(w,n,x,y);
         Word t=w;int m=n;t[i].j=a.mode;
         if(l==n){
           if(m==3)continue;
           t[m++]={i8(x),i8(y),0,0};
         }
         t[i].b^=1<<h;t[l].b^=1<<((h+3)%6);
         if(!t[l].b&&!t[l].j){t[l]=t[m-1];t[--m]={};}
         if(m!=n)sort_sites(t,m);
         f(t,factor*a.dot);
      }
   }
   diag+=totals[s.j]*factor;used&=~(1ull<<s.j);
   while(used){
      int j=__builtin_ctzll(used);
      if(totals[j]){Word t=w;t[i].j=j;f(t,totals[j]*factor);}
      used&=used-1;
   }
 }
 f(w,diag);
}

using Pos=pair<int,int>;
unordered_map<Word,int,Hash,Eq> idx;
vector<int> Wt;

void add(Word a,int m,int site,int rem,int weight){
 if(site==m){
   if(rem!=0)return;
   int i=words.size();ck(idx.emplace(a,i).second);
   words.push_back(a);Wt.push_back(weight);return;
 }
 for(int g=!a[site].b;g<64;g++)if(N[g]<=rem){
   a[site].j=g;add(a,m,site+1,rem-N[g],weight*W[g]);
 }
}
void enumerate(const vector<Pos>&v){
 int m=v.size();Word a={};
 vector<array<int,3>> edges;
 for(int i=0;i<m;i++){
   a[i].x=v[i].first;a[i].y=v[i].second;
   for(int j=i+1;j<m;j++)for(int d=0;d<6;d++)if(v[i].first+dx[d]==v[j].first&&v[i].second+dy[d]==v[j].second)edges.push_back({i,j,d});
 }
 for(int b=0;b<(1<<edges.size());b++){
   Word u=a;
   for(int k=0;k<int(edges.size());k++)if(b>>k&1){
     auto [i,j,d]=edges[k];u[i].b|=1<<d;u[j].b|=1<<((d+3)%6);
   }
   add(u,m,0,2+m-__builtin_popcount(b),m==3?1:m==2?6:36);
 }
}

using Z=__int128;
using L=long long;
string dec(Z x){if(x<0)return "-"+dec(-x);if(x<10)return string(1,'0'+int(x));return dec(x/10)+char('0'+int(x%10));}
int seed(int j){
 if(N[j]!=2)return 0;
 int a=__builtin_ctz(j),b=__builtin_ctz(j&(j-1));
 int d=min(b-a,6-b+a);
 return d==1?2:d==2?-5:6;
}
struct Entry{int j,z;};
// Finite real-space compression. The filter is solely a search method.
Pos center(Word&b){
 int n=len(b);Pos p={b[0].x,b[0].y};
 for(int i=0;i<n;i++){b[i].x-=p.first;b[i].y-=p.second;}
 return p;
}
vector<L> proposal(int t,bool anchor=false){
 int n=words.size();vector<L> cur(n),prev(n),next(n);
 vector<Entry> C;vector<int> rows;
 for(int i=0;i<n;i++){
   auto a=words[i];
   if(len(a)==2&&a[0].b==0)cur[i]=prev[i]=100*seed(a[0].j)*seed(a[1].j);
   rows.push_back(C.size());
   apply(a,Wt[i],[&](const Word&b,int z){
     Word rel=b;if(anchor)center(rel);auto it=idx.find(rel);if(it!=idx.end())C.push_back({it->second,z});
   });
 }
 rows.push_back(C.size());
 int shift=t==2?4:3,steps=t==2?64:75;
 for(int s=0;s<steps;s++){
   for(int i=0;i<n;i++){
     Z total=0;
     for(int h=rows[i];h<rows[i+1];h++){
       auto e=C[h];total+=Z(e.z)*cur[e.j];
     }
     Z v=2*Z(cur[i])-prev[i]+(Z(shift)*cur[i]*Wt[i]-2*total)/(16*Wt[i]);
     ck(-100000000000LL<=v&&v<=100000000000LL);
     next[i]=L(v);
   }
   swap(prev,cur);swap(cur,next);
 }
 return cur;
}
void acc(Z& a,Z z){ck(!__builtin_add_overflow(a,z,&a));}
struct packet{
 vector<Word> ws;
 vector<int> wt;
 unordered_map<Word,int,Hash,Eq> tab;
 vector<L> c;
};
packet make(int t,int r){
 idx.clear();Wt.clear();words.clear();vector<Pos> mid={{0,0},{dx[r],dy[r]}};sort(mid.begin(),mid.end());enumerate(mid);
 if(t==3){
 set<Pos> P;
 for(auto [x,y]:mid)for(int d=0;d<6;d++)P.emplace(x+dx[d],y+dy[d]);
 for(auto s:mid)P.erase(s);
 ck(P.size()==8);
 for(auto p:P){
    auto a=mid;a.push_back(p);sort(a.begin(),a.end());enumerate(a);
 }
 }
 int n=words.size();ck(n==(t==2?675:119037));
 auto v=proposal(t);
 return {move(words),move(Wt),move(idx),move(v)};
}
struct block{map<Pos,Z> D,U;};
block cross(const packet&a,const packet&b,int r){
 block z;
 for(int i=0;i<int(a.ws.size());i++){
   auto go=[&](const Word&w,int coeff,map<Pos,Z>&tab){
    int n=len(w);
    for(int h=0;h<n;h++){
       int x=w[h].x,y=w[h].y;
       if(findxy(w,n,x+dx[r],y+dy[r])==n)continue;
       Word v=w;for(int j=0;j<n;j++){v[j].x-=x;v[j].y-=y;}
       auto it=b.tab.find(v);if(it==b.tab.end())continue;
       acc(tab[{x,y}],Z(coeff)*a.c[i]*b.c[it->second]);
    }
   };
   go(a.ws[i],a.wt[i],z.D);
   apply(a.ws[i],a.wt[i],[&](const Word&w,int u){go(w,u,z.U);});
 }
 return z;
}
void horizontal(int t,block z){
 for(const auto& tab:{z.D,z.U})
   for(auto [d,n]:tab)ck(d.second==0&&abs(d.first)<=1);
 Z d0=z.D[{0,0}],d1=z.D[{1,0}],n0=z.U[{0,0}],n1=z.U[{1,0}];
 ck((z.D[{-1,0}]==d1&&z.U[{-1,0}]==n1));
 cout<<"D0 "<<dec(d0)<<" D1 "<<dec(d1)<<" N0 "<<dec(n0)<<" N1 "<<dec(n1)<<endl;
 for(int k:{-1,1}){
    Z d=d0+2*k*d1,u=n0+2*k*n1;
    ck(d>0&&u>0);
    cout<<"cos "<<k<<" E "<<setprecision(16)<<double(u)/(2*double(d))<<endl;
    ck(100000000000LL*u<2*(t==2?73047185362LL:54189129130LL)*d);
 }
}
using Matrix=array<array<block,3>,3>;
void certify(const Matrix& B,L p,int rank_gain){
 // Residual of 10^9 N - 2 p D after extracting two negative rank-one terms.
 map<Pos,Z> R[3][3];
 for(int i=0;i<3;i++)for(int j=i;j<3;j++){
   for(auto [d,n]:B[i][j].U)acc(R[i][j][d],1000000000*n);
   for(auto [d,n]:B[i][j].D)acc(R[i][j][d],-2*Z(p)*n);
 }
 Z c=-R[0][1][{0,0}];ck(c>0);
 const Pos shifts[2][3]={
   {{0,0},{0,0},{1,0}},
   {{0,0},{1,-1},{1,-1}}
 };
 for(const auto& s:shifts)for(int i=0;i<3;i++)for(int j=i;j<3;j++){
    Pos d={s[j].first-s[i].first,s[j].second-s[i].second};
    acc(R[i][j][d],c);
 }
 Z row[3]={};
 for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(auto [d,z]:R[i][j]){
   if(i==j&&d==Pos{})acc(row[i],z);
   else{
     Z q=z<0?-z:z;
     acc(row[i],q);
     if(i!=j)acc(row[j],q);
   }
 }
 cout<<"p "<<p<<" c "<<dec(c)<<" gain "<<rank_gain<<" slacks";
 for(auto r:row){ck(r<rank_gain*c);cout<<" "<<dec(rank_gain*c-r);}
 cout<<endl;
}
void packets(){
 auto a=make(2,0);
 horizontal(2,cross(a,a,0));
 packet b[3];
 for(int i=0;i<3;i++)b[i]=make(3,i);
 Matrix B;
 for(int i=0;i<3;i++)for(int j=i;j<3;j++)B[i][j]=cross(b[i],b[j],j);
 horizontal(3,B[0][0]);
 certify(B,542169000,0);
 certify(B,541753000,3);
 cout<<"PASS contact trials at all momenta"<<endl;
}

// A second trial using every connected support through three marks.
void near(){
 idx.clear();Wt.clear();words.clear();
 set<vector<Pos>> shapes;
 for(int m=0;m<64;m++)if(pop(m)<=2){
   vector<Pos> pts={{0,0}};
   for(int d=0;d<6;d++)if((m>>d)&1)pts.emplace_back(dx[d],dy[d]);
   sort(pts.begin(),pts.end());auto origin=pts[0];
   for(auto& p:pts){p.first-=origin.first;p.second-=origin.second;}
   shapes.insert(pts);
 }
 for(auto& p:shapes)enumerate(p);
 ck(shapes.size()==15&&words.size()==161324);
 auto v=proposal(3,true);
 map<Pos,Z> U; Z d=0;
 for(int i=0;i<int(words.size());i++){
   acc(d,Z(v[i])*v[i]*Wt[i]);
   apply(words[i],Wt[i],[&](Word b,int z){
      auto s=center(b);
      auto it=idx.find(b);
      if(it!=idx.end())acc(U[s],Z(v[i])*z*v[it->second]);
   });
 }
 Z u=0,err=0;
 ck(d>0);
 for(auto [s,h]:U){
   auto [x,y]=s;
   ck((U.at({-x,-y})==h));
   acc(u,h);
   int z=abs(x)+4*abs(y);
   if(h<0)acc(err,-h*z*z);
 }
 cout<<"Joint D "<<dec(d)<<" N "<<dec(u)<<" debit "<<dec(err)<<endl;
 ck(u*10000000<2*d*5406132);
 ck(10*(500000*u+err)<5406191*d);
 cout<<"PASS joint trial on |kx| <= .002 and |ky| <= .008"<<endl;
 cout<<setprecision(16)<<"k=0 "<<double(u)/(2*double(d))<<" box "<<double(500000*u+err)/(1000000*double(d))<<endl;
}
int main(){init();packets();near();}
