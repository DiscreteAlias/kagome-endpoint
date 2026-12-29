// Integer contact trial at excess two, through four marks.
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
using Word=array<Site,4>;
static_assert(sizeof(Word)==16);
struct Hash{size_t operator()(const Word&w)const{
 uint64_t h=0;
 for(int i=0;i<4;i++){uint32_t t;memcpy(&t,&w[i],4);h=(h^t)*0x9e3779b97f4a7c15ull;}
 return h^(h>>31);
}};
struct Eq{bool operator()(const Word&a,const Word&b)const{return !memcmp(&a,&b,sizeof a);}};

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
int len(const Word&w){int n=0;while(n<4&&(w[n].j||w[n].b))++n;return n;}
int findxy(const Word&w,int n,int x,int y){
  for(int i=0;i<n;++i)if(w[i].x==x&&w[i].y==y)return i;
  return n;
}
void sort_sites(Word&w,int n){
  ck(n>=1&&n<=4);
  for(int i=1;i<n;++i)for(int k=i;k>0&&w[k]<w[k-1];--k)swap(w[k],w[k-1]);
}
vector<Word> words;
// Generate images at absolute sites. Outputs with five marks are never tested.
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
           if(m==4)continue;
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
   add(u,m,0,2+m-__builtin_popcount(b),m==4?1:m==3?6:m==2?36:216);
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
// Emit coefficients 8 times those taking the canonical amplitudes
// into a particular translated and rotated output word with <=3 marks.
template<class F> inline void rotate_back(const Word&w,int g,F emit){
 int m=len(w);ck(m<=3);
 Word a={};for(int i=0;i<m;i++){
    auto [x,y]=rotate({w[i].x,w[i].y},inv(g));
    a[i]={i8(x),i8(y),w[i].j,i8(rsite(w[i].b,inv(g),false))};
 }
 sort_sites(a,m);int x=a[0].x,y=a[0].y;
 for(int i=0;i<m;i++){a[i].x-=x;a[i].y-=y;}
 int mul=(8>>m)*((m+1)%2?chi(g):1);
 auto recurse=[&](auto&& f,int i,int z)->void{
    if(i==m){emit(idx.at(a),z);return;}
    int r=a[i].j;
    for(auto [j,d]:coeff[g][r]){a[i].j=j;f(f,i+1,z*d);}
    a[i].j=r;
 };
 recurse(recurse,0,mul);
}
map<Shape,int> target;
vector<Shape> SH;
vector<int> order,dim,first,orbit;
// First grow connected supports, then include all nonempty subsets.
void shapes(){
 words.reserve(2100000);
 idx.reserve(2100000);
 Wt.reserve(2100000);
 set<Shape> pool[5];pool[1]={{{0,0}}};
 for(int m=1;m<=3;m++)for(auto s:pool[m])for(auto [x,y]:s)for(int h=0;h<6;h++){
   Pos p={x+dx[h],y+dy[h]};
   if(find(s.begin(),s.end(),p)==s.end()){
      auto b=s;b.push_back(p);pool[m+1].insert(free_shape(b));
   }
 }
 for(int m=4;m>=2;m--)for(auto s:pool[m])for(int i=0;i<m;i++){
    auto b=s;b.erase(b.begin()+i);
    pool[m-1].insert(free_shape(b));
 }
 for(int m=1;m<=4;m++){
   for(auto s:pool[m]){
     int lo=words.size();enumerate(s);int hi=words.size();
     set<Shape> gg;
     for(int g=0;g<12;g++){auto h=tr(s,g);gg.insert(h);target.emplace(h,g);}
     SH.push_back(s);order.push_back(m);dim.push_back(hi-lo);first.push_back(lo);orbit.push_back(gg.size());
     cout<<"shape "<<m<<" d "<<(hi-lo)<<" orbit "<<gg.size()<<" to "<<hi<<endl;
   }
 }
}
struct Entry{int j,z;};
vector<Entry> C,Pr;
vector<int> block,enddir,rowpr,stab,D;
int n,small;
// For displaced terms, metric records |12 * (mean(S) - mean(S\{p}))|^2.
vector<unsigned char> metric;
Pos barycenter(const Shape&s){
 Pos r={0,0};
 int mul=12/int(s.size());
 for(auto [x,y]:s){r.first+=mul*x;r.second+=mul*y;}
 return r;
}
int norm2(Pos d,Pos e){
 int x=d.first-e.first,y=d.second-e.second;
 int z=x*x+x*y+y*y;ck(z>=0&&z<=250);
 // Equal squared lengths must be in one D6 orbit to group their cosines.
 static map<int,Pos> seen;
 Pos delta={x,y};
 auto anchor=seen.emplace(z,delta).first->second;
 bool ok=false;
 for(int g=0;g<12;g++)ok|=rotate(anchor,g)==delta;
 ck(ok);
 return z;
}
// D = 8 times squared norm. C = 8 times doubled cost.
// Lower layers use a stabilizer projector. Each distinct orientation at
// four marks uses one chosen lift and needs no stabilizer constraint.
void build(){
 n=words.size();
 C.reserve(26000000);
 metric.reserve(26000000);
 D.resize(n);
 for(int s=0;s<int(SH.size());s++){
   int m=order[s],o=orbit[s],lo=first[s],hi=lo+dim[s];
   vector<int> st;
   for(int g=0;g<12;g++)if(tr(SH[s],g)==SH[s])st.push_back(g);
   ck(int(st.size())*o==12);
   for(int i=lo;i<hi;i++){
      D[i]=8*o*Wt[i];
      if(m<=3){
        stab.push_back(8*st.size());rowpr.push_back(Pr.size());
        for(int g:st)rotate_back(words[i],g,[&](int j,int a){Pr.push_back({j,a});});
      }
      block.push_back(C.size());
      // Keep direct upper triangles. Collect changes in support only
      // on the larger side, and transform the smaller image back.
      pair<Word,int> removed[128];int nr=0;
      apply(words[i],Wt[i],[&](const Word&v,int z){
        int l=len(v);
        if(l==m){int j=idx.at(v);ck(j>=lo&&j<hi);if(j>=i)C.push_back({j,z*8*o});}
        else if(l==m-1){ck(nr<128);removed[nr++]={v,z};}
      });
      enddir.push_back(C.size());metric.resize(C.size());
      for(int h=0;h<nr;h++){
        auto [v,z]=removed[h];Shape p;
        for(int j=0;j<m-1;j++)p.emplace_back(v[j].x,v[j].y);
        auto tg=target.find(tr(p,0));ck(tg!=target.end());
        int l=norm2(barycenter(SH[s]),barycenter(p));
        rotate_back(v,tg->second,[&](int j,int a){
          ck(j<lo);C.push_back({j,z*a*o});metric.push_back(l);
        });
      }
   }
   cout<<"block "<<s<<" nnz "<<C.size()<<endl;
 }
 block.push_back(C.size());rowpr.push_back(Pr.size());small=stab.size();
}

using V=vector<L>;
void projector(V&x,int finish){
 V tmp(small);
 for(int i=0;i<small;i++){
   Z z=0;
   for(int j=rowpr[i];j<rowpr[i+1];j++)z+=Pr[j].z*Z(x[Pr[j].j]);
   if(finish)ck(96%stab[i]==0);
   z*=finish?96:1;z/=stab[i];
   ck(-100000000000000LL<z&&z<100000000000000LL);tmp[i]=L(z);
 }
 copy(tmp.begin(),tmp.end(),x.begin());
 if(finish)for(int i=small;i<n;i++)x[i]*=96;
}
void run(){
 V u(n),v(n),y(n);
 for(int i=0;i<dim[0];i++)if(words[i][0].j==21||words[i][0].j==42)u[i]=32768;
 v=u;
 constexpr L limit=2000000000;
 V rowmax(n);
 for(int i=0;i<n;i++)for(int a=block[i];a<block[i+1];a++){
   auto [j,z]=C[a];ck(abs(z)<1000000000);
   rowmax[i]+=abs(z);if(i!=j)rowmax[j]+=abs(z);
 }
 for(int i=0;i<n;i++)ck(rowmax[i]<2000000000LL&&0<D[i]&&D[i]<20000000);
 // This integer recurrence only proposes the vector.
 for(int step=0;step<95;step++){
    fill(y.begin(),y.end(),0);
    for(int i=0;i<n;i++){
       L r=0;
       for(int a=block[i];a<block[i+1];a++){
         auto [j,z]=C[a];r+=z*u[j];if(j!=i)y[j]+=z*u[i];
       }
       y[i]+=r;
    }
    for(int i=0;i<n;i++)y[i]=2*u[i]-v[i]+(D[i]*u[i]-y[i])/(9*D[i]);
    projector(y,0);swap(u,v);swap(y,u);
    for(auto x:u)ck(-limit<=x&&x<=limit);
 }
 // The final proposal is exactly 96 times the projected vector.
 projector(u,1);
 for(int i=0;i<small;i++){
   Z z=0;
   for(int j=rowpr[i];j<rowpr[i+1];j++)z+=Pr[j].z*Z(u[Pr[j].j]);
   ck(z==stab[i]*Z(u[i]));
 }
 auto add=[](Z&a,Z b){ck(!__builtin_add_overflow(a,b,&a));};
 Z norm=0,num=0,debit=0,total[256]={};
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
 for(int h=0;h<256;h++)if(total[h]){
    cout<<"h "<<h<<" cross "<<dec(total[h])<<endl;
    if(total[h]<0)add(debit,-h*total[h]);
 }
 cout<<"Norm "<<dec(norm)<<" numerator "<<dec(num)<<" debit "<<dec(debit)<<endl;
 // q = kx^2 + ky^2 - kx ky. At q <= r/10^6, prove E < p/10^6.
 auto test=[&](int r,int p){
   Z lhs=432000000*num+Z(r)*debit, rhs=Z(864)*p*norm;
   ck(lhs<rhs);
   cout<<"q <= "<<r<<"/10^6 upper "<<setprecision(14)
       <<double(lhs)/double(864000000*norm)<<" < "<<p<<"/10^6"<<endl;
 };
 // A separate comparison gives the global slope bound 0.051508.
 ck(1000000*debit<864*51508*norm);
 test(0,416608);
 test(51,416611);
 test(84,416613);
 test(7500,417000);
 test(26000,417948);
 test(27000,418000);
 test(250000,429485);
}
int main(){
 init();
 actions();
 shapes();
 build();
 ck(n==2045625&&small==95132&&metric.size()==C.size());
 run();
}
