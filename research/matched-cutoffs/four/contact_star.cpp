// Local one-excess supports through three marked centers. Words include both ends of occupied bridges.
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
const int P[5]={2,4,8,16,32};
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
vector<Word> words;
// Generate local images in fixed coordinates.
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
         if(m!=n){for(int aa=1;aa<m;aa++)for(int z=aa;z>0&&t[z]<t[z-1];--z)swap(t[z],t[z-1]);}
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
vector<int> Wt,S,M;
vector<int> ii,jj,zz;
void add(Word a,int m,int s,int site,int rem,int weight){
 if(site==m){
   if(rem!=0)return;
   int i=words.size();ck(idx.emplace(a,i).second);
   words.push_back(a);Wt.push_back(weight);S.push_back(s);M.push_back(m);return;
 }
 for(int g=!a[site].b;g<64;g++)if(N[g]<=rem){
   a[site].j=g;add(a,m,s,site+1,rem-N[g],weight*W[g]);
 }
}
void enumerate(const vector<Pos>&v,int s,int charge){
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
   add(u,m,s,0,charge+m-__builtin_popcount(b),m==3?1:m==2?6:36);
 }
}
bool started;
extern "C" int generate(int m,int *coords,int charge){
 if(!started){started=true;init();}
 words.clear();Wt.clear();S.clear();M.clear();idx.clear();
 ii.clear();jj.clear();zz.clear();
 for(int i=0;i<m;i++){
   vector<Pos> p;
   for(int l=0;l<3;l++)if(coords[6*i+2*l]!=99)p.emplace_back(coords[6*i+2*l],coords[6*i+2*l+1]);
   enumerate(p,i,charge);
 }
 for(int i=0;i<int(words.size());i++)apply(words[i],Wt[i],[i](const Word&t,int z){
  auto it=idx.find(t);if(it==idx.end())return;
  ii.push_back(i);jj.push_back(it->second);zz.push_back(z);
 });
 return words.size();
}
extern "C" int nnz(){return ii.size();}
extern "C" int* data(int j){
 vector<int>* t[]={&Wt,&S,&M,&ii,&jj,&zz};return t[j]->data();
}
extern "C" int8_t *sites(){return (int8_t*)words.data();}

// One-sided Schur rounding. Input must be symmetric row-major, overwritten.
using i64=int64_t;
using wide=__int128;
extern "C" int proves(int n,i64*a){
  auto trim=[](wide x){ck(x>-(wide(1)<<62)&&x<(wide(1)<<62));return i64(x);};
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)ck(trim(a[i*n+j])==a[j*n+i]);
  for(int k=0;k<n;k++){
    i64 p=a[k*n+k];if(p<=0)return k;
    for(int i=k+1;i<n;i++){
      if(a[k*n+i]) for(int j=i;j<n;j++)if(a[k*n+j])
        a[i*n+j]=trim(wide(a[i*n+j])-wide(a[k*n+i])*a[k*n+j]/p);
      a[i*n+i]=trim(wide(a[i*n+i])-(n-k-1));
    }
  }
  return n;
}
extern "C" void squares(int n,i64*a,uint64_t*pair){
  // Inputs bounded by 2^44, fewer than 2^24 squared entries.
  ck(n>=0&&n<(1<<24));
  wide sum=0;
  for(int i=0;i<n;i++){ck(a[i]>-(1LL<<44)&&a[i]<(1LL<<44));sum+=wide(a[i])*a[i];}
  pair[0]=uint64_t(sum);pair[1]=uint64_t(sum>>64);
}
