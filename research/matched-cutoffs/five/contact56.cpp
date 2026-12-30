// Integer contact trial at excess two, through six marks.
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
using Word=array<Site,6>;
static_assert(sizeof(Word)==24);
struct Act{int mode,b,dot;};
vector<Act> act[6][64][2];
int A[64][64],W[64],N[64];

void init(){
 // At side h, h and h+1 are the active ring sites.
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
int len(const Word&w){int n=0;while(n<6&&(w[n].j||w[n].b))++n;return n;}
int findxy(const Word&w,int n,int x,int y){
  for(int i=0;i<n;++i)if(w[i].x==x&&w[i].y==y)return i;
  return n;
}
void sort_sites(Word&w,int n){
  ck(n>=1&&n<=6);
  for(int i=1;i<n;++i)for(int k=i;k>0&&w[k]<w[k-1];--k)swap(w[k],w[k-1]);
}
vector<Word> words;
// Generate images at absolute sites. Outputs with seven marks are never tested.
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
           if(m==6)continue;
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
// Linear probing. A hash only routes a lookup, equality tests the entire word.
struct Index {
 static constexpr int cap=1<<24;
 vector<int> slots;
 Index():slots(cap,-1){}
 void clear(){fill(slots.begin(),slots.end(),-1);}
 int& find(const Word&w){
    uint64_t h=0;
    for(int i=0;i<3;i++){
       uint64_t t;memcpy(&t,&w[2*i],8);
       h=(h^t)*0x9e3779b97f4a7c15ull;h^=h>>29;
    }
    for(int pos=int(h>>40);;pos=(pos+1)&(cap-1)){
       int& j=slots[pos];
       if(j<0||!memcmp(&words[j],&w,sizeof w))return j;
    }
 }
 int at(const Word&w){int i=find(w);ck(i>=0);return i;}
 bool insert(Word w){
    int& i=find(w);if(i>=0)return false;
    ck(words.size()<cap/2);
    i=words.size();words.push_back(w);return true;
 }
} idx;
vector<int> Wt;

void add(Word a,int m,int site,int rem,int weight){
 if(site==m){
   if(rem!=0)return;
   ck(idx.insert(a));Wt.push_back(weight);return;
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
   add(u,m,0,2+m-__builtin_popcount(b),m==4?36:m==3?216:m==2?1296:7776);
 }
}

using Z=__int128;
using L=long long;
string dec(Z x){if(x<0)return "-"+dec(-x);if(x<10)return string(1,'0'+int(x));return dec(x/10)+char('0'+int(x%10));}

// Rotation R(x,y)=(-y,x+y), reflection F(x,y)=(x+y,-y).
// g=0..5 denotes R^g. g=6..11 denotes R^(g−6) F.
using Shape=vector<Pos>;
Pos rotate(Pos p,int g){
 auto [x,y]=p;
 if(g>=6){x+=y;y=-y;}
 for(int i=0;i<g%6;i++){int s=x;x=-y;y+=s;}
 return {x,y};
}
Shape tr(Shape s,int g){
 for(auto&p:s)p=rotate(p,g);
 sort(s.begin(),s.end());auto [x,y]=s[0];
 for(auto&p:s){p.first-=x;p.second-=y;}
 return s;
}
Shape free_shape(Shape s){
 Shape q=tr(s,0);for(int g=1;g<12;g++)q=min(q,tr(s,g));return q;
}
int inv(int g){return g<6?(6-g)%6:g;}
int side(int h,int g){return ((g>=6?6-h:h)+g)%6;}
int spin(int h,int g){return ((g>=6?7-h:h)+g)%6;}
int chi(int g){return (g%2)^(g>=6)?-1:1;}
int rsite(int a,int g,bool isring){
 int z=0;for(int h=0;h<6;h++)if(a>>h&1)z|=1<<(isring?spin(h,g):side(h,g));
 return z;
}
vector<pair<int,int>> coeff[12][64];
void actions(){
 for(int g=0;g<12;g++)for(int r=0;r<64;r++){
    int sum=0;
    for(int j=0;j<64;j++){
       int dot=0;
       for(int k=0;k<64;k++)if(A[j][k])dot+=A[r][rsite(k,g,true)]*A[j][k];
       int z=2*dot/W[r];
       ck(z*W[r]==2*dot);
       if(z){ck(N[r]==N[j]&&((j==0)==(r==0)));coeff[g][r].emplace_back(j,z);}
       sum+=dot*dot*12/W[j];
    }
    ck(sum==W[r]*12);
 }
}
// Emit coefficients 64 times those taking the canonical amplitudes
// into a particular translated and rotated output word with <=6 marks.
template<class F> inline void rotate_back(const Word&w,int g,F emit){
 int m=len(w);ck(m<=6);
 Word a={};for(int i=0;i<m;i++){
    auto [x,y]=rotate({w[i].x,w[i].y},inv(g));
    a[i]={i8(x),i8(y),w[i].j,i8(rsite(w[i].b,inv(g),false))};
 }
 sort_sites(a,m);int x=a[0].x,y=a[0].y;
 for(int i=0;i<m;i++){a[i].x-=x;a[i].y-=y;}
 int mul=(64>>m)*((m+1)%2?chi(g):1);
 auto recurse=[&](auto&& f,int i,int z)->void{
    if(i==m){emit(a,z);return;}
    int r=a[i].j;
    for(auto [j,d]:coeff[g][r]){a[i].j=j;f(f,i+1,z*d);}
    a[i].j=r;
 };
 recurse(recurse,0,mul);
}
map<Shape,int> target;
vector<Shape> SH;
vector<int> order,dim,first,orbit;
// The four-mark seed uses every connected shape through four and their subsets.
vector<L> initial;
set<Shape> pool[7];
void addshape(const Shape&s){
 set<Shape> gg;
 for(int g=0;g<12;g++){auto h=tr(s,g);gg.insert(h);target.emplace(h,g);}
 SH.push_back(s);order.push_back(s.size());orbit.push_back(gg.size());
}
void shapes(){
 words.reserve(5500000);Wt.reserve(5500000);
 pool[1]={{{0,0}}};
 for(int m=1;m<=5;m++)for(auto s:pool[m])for(auto [x,y]:s)for(int h=0;h<6;h++){
   Pos p={x+dx[h],y+dy[h]};
   if(find(s.begin(),s.end(),p)==s.end()){
      auto b=s;b.push_back(p);pool[m+1].insert(free_shape(b));
   }
 }
 for(int m=4;m>=2;m--)for(auto s:pool[m])for(int i=0;i<m;i++){
    auto b=s;b.erase(b.begin()+i);
    pool[m-1].insert(free_shape(b));
 }
 for(int m=1;m<=4;m++)for(auto s:pool[m]){
    int lo=words.size();enumerate(s);int hi=words.size();
    addshape(s);first.push_back(lo);dim.push_back(hi-lo);
 }
 ck(words.size()==2045625);
}
int weight(const Word&w){
 int wt=1;for(auto a:w)wt*=W[a.j];return wt;
}
// Rank top-layer coefficients by individual norm contribution per orientation.
// Retain a sparse subset. Expand from the highest-ranked parents.
void grow(int m,int retain,int expand,int twice){
 int start=find(order.begin(),order.end(),m)-order.begin(),stop=order.size();
 int lo=first[start];
 vector<pair<Z,int>> score;
 for(int i=lo;i<int(words.size());i++)
   score.emplace_back(-Z(initial[i])*initial[i]*Wt[i],i);
 ck(twice<=expand&&expand<=retain&&retain<=int(score.size()));
 partial_sort(score.begin(),score.begin()+retain,score.end());
 vector<int> tag(words.size());
 for(int i=0;i<retain;i++)tag[score[i].second]=i<twice?3:i<expand?2:1;
 vector<vector<pair<Word,L>>> saved(stop);
 vector<vector<pair<Word,bool>>> parents(stop);
 for(int r=start;r<stop;r++)for(int i=first[r];i<first[r]+dim[r];i++){
    if(tag[i])saved[r].emplace_back(words[i],initial[i]);
    if(tag[i]>=2)parents[r].emplace_back(words[i],tag[i]==3);
 }
 idx.clear();words.resize(lo);Wt.resize(lo);initial.resize(lo);
 for(int i=0;i<lo;i++)idx.find(words[i])=i;
 for(int r=start;r<stop;r++){
    first[r]=words.size();
    for(auto [t,v]:saved[r]){
       ck(idx.insert(t));
       initial.push_back(v);
    }
    // Every term of each stabilizer action must be represented.
    for(int i=first[r];i<int(words.size());i++)for(int g=0;g<12;g++)
       if(tr(SH[r],g)==SH[r])
          rotate_back(words[i],g,[&](Word t,int){idx.insert(t);});
    dim[r]=words.size()-first[r];
    initial.resize(words.size());
 }
 cout<<"retained through "<<m<<" marks "<<words.size()<<endl;
 for(auto s:pool[m+1])addshape(s);
 vector<vector<Word>> rows(SH.size()),extra(SH.size());
 for(int r=start;r<stop;r++){
    auto s=SH[r];
    map<Pos,pair<int,int>> lift;
    for(auto [x,y]:s)for(int h=0;h<6;h++){
       Pos p={x+dx[h],y+dy[h]};
       if(find(s.begin(),s.end(),p)==s.end()){
          Shape b=s;b.push_back(p);
          int t=find(SH.begin()+stop,SH.end(),free_shape(b))-SH.begin();
          ck(t<int(SH.size()));
          lift[p]={t,target.at(tr(b,0))};
       }
    }
    for(auto [w,priority]:parents[r]){
       apply(w,weight(w),[&](const Word&t,int){
          if(len(t)!=m+1)return;
          int d=0;while(d<=m&&findxy(w,m,t[d].x,t[d].y)!=m)++d;
          ck(d<=m);
          auto [l,g]=lift.at({t[d].x,t[d].y});
          rotate_back(t,g,[&](const Word&b,int){(priority?extra:rows)[l].push_back(b);});
       });
    }
 }
 for(int s=stop;s<int(SH.size());s++){
    first.push_back(words.size());
    auto direct=[&](int from,int to){
       for(int i=from;i<to;i++){
          Word w=words[i];
          apply(w,weight(w),[&](Word t,int){
             if(len(t)==m+1)idx.insert(t);
          });
       }
    };
    // Two direct steps from priority parents, one from the others.
    for(auto w:extra[s])idx.insert(w);
    int boundary=words.size();
    direct(first[s],boundary);
    for(auto w:rows[s])idx.insert(w);
    direct(boundary,words.size());
    dim.push_back(words.size()-first[s]);
 }
 for(int i=lo;i<int(words.size());i++)Wt.push_back(weight(words[i]));
 initial.resize(words.size());
 cout<<"grown to "<<m+1<<" marks "<<words.size()<<endl;
}

struct Entry{int j; L z;};
vector<Entry> C,Pr;
vector<int> block,enddir,rowpr,stab,D;
int n,small;
// Metric records the symmetry orbit of 60 * (mean(S) - mean(S\{p})).
vector<uint16_t> metric;
Pos barycenter(const Shape&s){
 Pos r={0,0};
 int mul=60/int(s.size());
 for(auto [x,y]:s){r.first+=mul*x;r.second+=mul*y;}
 return r;
}
vector<int> radius;
int norm2(Pos d,Pos e){
 int x=d.first-e.first,y=d.second-e.second;
 int z=x*x+x*y+y*y;ck(z>=0&&z<65536);
 static map<Pos,int> seen;
 Pos delta={x,y},anchor=delta;
 for(int g=0;g<12;g++)anchor=min(anchor,rotate(delta,g));
 auto [it,added]=seen.emplace(anchor,radius.size());
 if(added){radius.push_back(z);ck(radius.size()<=65536);}
 return it->second;
}
// D and C scale the norm and doubled cost by 32 * 6^stage.
// Remove the excess 6^(6-stage) from the six-slot word weights.
int stage;
L entry(L x){
 int div=stage==4?36:stage==5?6:1;
 ck(x%div==0&&abs(x/div)<100000000000LL);
 return x/div;
}
// Lower layers use a stabilizer projector. Each distinct orientation at
// the top layer uses one chosen lift and needs no stabilizer constraint.
void check_word(const Word&w,int s){
 int m=order[s],particles=0;
 ck(len(w)==m);
 for(int i=0;i<m;i++){
    auto [x,y,j,b]=w[i];
    ck(Pos(x,y)==SH[s][i]&&0<=j&&j<64&&0<=b&&b<64&&(b||j));
    particles+=2*N[j]+pop(b);
    for(int h=0;h<6;h++)if(b>>h&1){
       int l=findxy(w,m,x+dx[h],y+dy[h]);
       ck(l<m&&(w[l].b>>((h+3)%6)&1));
    }
 }
 ck(particles==2*(m+2));
 for(int i=m;i<6;i++)ck(!(w[i].x||w[i].y||w[i].j||w[i].b));
}
void build(int mmax){
 stage=mmax;
 C.clear();Pr.clear();metric.clear();
 block.clear();enddir.clear();stab.clear();rowpr.clear();
 n=words.size();
 C.reserve(100000000);
 metric.reserve(100000000);
 D.resize(n);
 for(int s=0;s<int(SH.size());s++){
   int m=order[s],o=orbit[s],lo=first[s],hi=lo+dim[s];
   vector<int> st;
   for(int g=0;g<12;g++)if(tr(SH[s],g)==SH[s])st.push_back(g);
   ck(int(st.size())*o==12);
   for(int i=lo;i<hi;i++){
      check_word(words[i],s);ck(weight(words[i])==Wt[i]);
      ck(32LL*o*Wt[i]<=INT_MAX);D[i]=entry(32LL*o*Wt[i]);
      if(m<stage){
        stab.push_back(32*st.size());rowpr.push_back(Pr.size());
        for(int g:st)rotate_back(words[i],g,[&](const Word&t,int a){ck(a%2==0);Pr.push_back({idx.at(t),a/2});});
      }
      block.push_back(C.size());
      // Keep direct upper triangles. Collect changes in support only
      // on the larger side, and transform the smaller image back.
      pair<Word,int> removed[128];int nr=0;
      apply(words[i],Wt[i],[&](const Word&v,int z){
        int l=len(v);
        if(l==m){
          int j=idx.find(v);
          if(j<0){ck(m>=4);return;}
          ck(j>=lo&&j<hi);
          if(j>=i)C.push_back({j,entry(L(z)*32*o)});
        }
        else if(l==m-1){ck(nr<128);removed[nr++]={v,z};}
      });
      enddir.push_back(C.size());metric.resize(C.size());
      for(int h=0;h<nr;h++){
        auto [v,z]=removed[h];Shape p;
        for(int j=0;j<m-1;j++)p.emplace_back(v[j].x,v[j].y);
        auto tg=target.find(tr(p,0));if(tg==target.end()){ck(m>=5);continue;}
        int l=norm2(barycenter(SH[s]),barycenter(p));
        rotate_back(v,tg->second,[&](const Word&t,int a){
          int j=idx.find(t);
          if(j<0){ck(m>=5);return;}
          ck(a%2==0&&j<lo);
          C.push_back({j,entry(L(z)*(a/2)*o)});metric.push_back(l);
        });
      }
   }
   ck(C.size()<100000000&&Pr.size()<100000000&&C.size()==metric.size());
 }
 block.push_back(C.size());rowpr.push_back(Pr.size());small=stab.size();
 cout<<"stage "<<stage<<" coefficients "<<n<<" lower "<<small<<" matrix "<<C.size()<<endl;
}

using V=vector<L>;
void projector(V&x,int finish){
 V tmp(small);
 for(int i=0;i<small;i++){
   Z z=0;
   for(int j=rowpr[i];j<rowpr[i+1];j++)z+=Pr[j].z*Z(x[Pr[j].j]);
   if(finish)ck(384%stab[i]==0);
   z*=finish?384:1;z/=stab[i];
   ck(-100000000000000LL<z&&z<100000000000000LL);tmp[i]=L(z);
 }
 copy(tmp.begin(),tmp.end(),x.begin());
 if(finish)for(int i=small;i<n;i++)x[i]*=384;
}
void run(){
 V u(n),v(n),y(n);
 L limit=stage==6?16777216L:stage==5?100000000L:268435456L;
 if(stage==4){
    for(int i=0;i<dim[0];i++)if(words[i][0].j==21||words[i][0].j==42)u[i]=32768;
 }else{
    for(int i=0;i<n;i++)u[i]=initial[i]/(stage==5?1536:6144);
    projector(u,0);
 }
 for(auto x:u)ck(-limit<=x&&x<=limit);
 v=u;
 V rowmax(n);
 for(int i=0;i<n;i++)for(int a=block[i];a<block[i+1];a++){
   auto [j,z]=C[a];
   rowmax[i]+=abs(z);if(i!=j)rowmax[j]+=abs(z);
 }
 L bound=*max_element(rowmax.begin(),rowmax.end());
 cout<<"max row "<<bound<<" max D "<<*max_element(D.begin(),D.end())<<endl;
 for(int i=0;i<n;i++)ck(D[i]>0&&Z(rowmax[i]+D[i])*limit<LLONG_MAX);
 // This integer recurrence only proposes the vector.
 int steps=stage==4?95:stage==5?68:62;
 L den=stage==4?9:stage==5?13:16;
 for(int step=0;step<steps;step++){
    fill(y.begin(),y.end(),0);
    for(int i=0;i<n;i++){
       L r=0;
       for(int a=block[i];a<block[i+1];a++){
         auto [j,z]=C[a];r+=z*u[j];if(j!=i)y[j]+=z*u[i];
       }
       y[i]+=r;
    }
    for(int i=0;i<n;i++)y[i]=2*u[i]-v[i]+(D[i]*u[i]-y[i])/(den*D[i]);
    projector(y,0);swap(u,v);swap(y,u);
    L mx=0;for(auto x:u)mx=max(mx,abs(x));
    while(mx>limit){for(auto &x:u)x/=2;for(auto &x:v)x/=2;mx/=2;}
 }
 // The final proposal is exactly 384 times the projected vector.
 projector(u,1);
 for(int i=0;i<small;i++){
   Z z=0;
   for(int j=rowpr[i];j<rowpr[i+1];j++)z+=Pr[j].z*Z(u[Pr[j].j]);
   ck(z==stab[i]*Z(u[i]));
 }
 auto add=[](Z&a,Z b){ck(!__builtin_add_overflow(a,b,&a));};
 Z norm=0,num=0,debit=0,total[65536]={};
 for(int i=0;i<n;i++){
   add(norm,Z(D[i])*u[i]*u[i]);
   for(int a=block[i];a<block[i+1];a++){
     auto [j,z]=C[a];
     Z w=Z(z)*u[i]*u[j]*(i==j?1:2);
     add(num,w);
     if(a>=enddir[i])add(total[metric[a]],w);
   }
 }
 ck(norm>0&&num>0);
 for(int h=0;h<int(radius.size());h++)if(total[h]<0)add(debit,-radius[h]*total[h]);
 cout<<"Norm "<<dec(norm)<<" numerator "<<dec(num)<<" debit "<<dec(debit)<<endl;
 // q = kx^2 + ky^2 - kx ky. At q <= r/10^6, prove E < p/10^6.
 const Z deno=Z(21600)*norm;
 Z slope=1000000*debit/deno+1;
 ck(1000000*debit<slope*deno);
 cout<<"slope < "<<dec(slope)<<"/10^6"<<endl;
 for(int r:{0,51,84,7500,26000,250000}){
    Z lhs=Z(10800000000LL)*num+Z(r)*debit;
    Z p=lhs/deno+1;
    ck(lhs<p*deno);
    cout<<"q <= "<<r<<"/10^6 upper "<<setprecision(14)
        <<double(lhs)/(1e6*double(deno))<<" < "<<dec(p)<<"/10^6"<<endl;
 }
 initial.swap(u);
}
int main(){
 init();actions();shapes();build(4);run();
 grow(4,240000,54000,1600);build(5);run();
 grow(5,230000,14000,220);build(6);run();
}
