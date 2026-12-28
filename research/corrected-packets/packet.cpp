// Direct displacement sums in the ring-mode basis, including the four-token correction.
// Build with g++ -std=c++17 -O3 packet.cpp -o packet.
// Input is one plain text witness on stdin. The optional argument names a correction file to create.
#include <bits/stdc++.h>
using namespace std;
using Z=__int128;
using Key=array<uint16_t,8>;
using I=long long;
void check(bool b){if(!b)throw runtime_error("inconsistent coefficient, label or geometry");}
void print(Z z){if(z<0){cout<<"-";z=-z;}if(z>=10)print(z/10);cout<<int(z%10);}
const int dx[]={1,0,-1,-1,0,1},dy[]={0,1,1,0,-1,-1};
struct Hash{
 size_t operator()(const Key& a)const{
  size_t x=145799;
  for(int t:a)x=(x+t)*0x9e3779b185ebca87ULL;
  return x^(x>>30);
 }
};
int W[64],popu[64];
struct Transition{int mode,bridge,dot;};
vector<Transition> action[6][64][2];
void prepare(){
 int A[64][64]={};
 int v[][6]={{1,-1,1,-1,1,-1},{1,1,1,1,1,1},{2,1,-1,-2,-1,1},
    {0,1,1,0,-1,-1},{2,-1,-1,2,-1,-1},{0,1,-1,0,1,-1}};
 for(int j=0;j<6;j++)for(int r=0;r<6;r++)A[j?1<<j:0][1<<r]=v[j][r];
 A[1][0]=1;
 for(int j=3;j<64;j++)if((j&(j-1))!=0)A[j][j]=1;
 for(int j=0;j<64;j++){
  for(int m=0;m<64;m++)if(A[j][m]){W[j]+=A[j][m]*A[j][m];popu[j]=__builtin_popcount(m);}
  check(W[j]>0&&W[j]<=12);
  for(int l=0;l<j;l++){int z=0;for(int m=0;m<64;m++)z+=A[j][m]*A[l][m];check(z==0);}
 }
 for(int r=0;r<6;r++)for(int j=0;j<64;j++)for(int b=0;b<=1;b++){
   const int bit[]={1<<r,1<<((r+1)%6),64};int out[128]={};
   for(int m=0;m<64;m++)if(int a=A[j][m]){
     int x=m+64*b;int q=__builtin_popcount(x&(bit[0]+bit[1]+bit[2]));
     out[x]+=a*q*q; // Twice the cost at Delta=1.
     for(int t:bit)if(t&x)for(int u:bit)if(!(u&x))out[x^t^u]+=a;
   }
   for(int l=0;l<64;l++)for(int c=0;c<=1;c++){
     int z=0;for(int m=0;m<64;m++)z+=out[m+64*c]*A[l][m];
     if(z){check((l||c)&&(j||b)&&popu[j]+b==popu[l]+c&&abs(z)<=108);
       action[r][j][b].push_back({l,c,z});}
   }
 }
}
int X(int t){return t/4096-8;}
int Y(int t){return t/128%32-16;}
int J(int t){return t%128;}
int slot(int x,int y,int j){
 check(-8<=x&&x<8&&-16<=y&&y<16&&j>0&&j<=66);
 return 4096*(x+8)+128*(y+16)+j;
}
struct Coeff {I c=0,d=0,v=0;};
unordered_map<Key,Coeff,Hash> all;
using Lookup=decltype(all)::value_type;
int length(const Key& w){int n=0;while(n<8&&w[n])n++;return n;}
I weight(const Key& w){
 int q=0,r=0;I a=46656;
 for(int t:w)if(t){
   int j=J(t);if(j>=64)q++;else{q+=popu[j]-1;r++;check(a%6==0);a=(a/6)*W[j];}
 }
 check(q==1&&r<=5&&a<=1492992);
 return a;
}
void scatter(const Key& w,I c,int mult,map<pair<int,int>,Z>& table){
 int n=length(w);
 I g=weight(w);
 auto act=[&](int x,int y,int s,int ri,int bi){
   int j=ri<0?0:J(w[ri]);
   int x0=x+(s>=3?dx[s]:0),y0=y+(s>=3?dy[s]:0),l=64+s%3;
   check(g%W[j]==0);
   I factor=g/W[j];
   Key t={};int k=0;
   for(int i=0;i<n;i++)if(i!=ri&&i!=bi)t[k++]=w[i];
   for(auto a:action[s][j][bi>=0]){
     if(k+(a.mode!=0)+a.bridge>8)continue;
     int m=k;Key r=t;
     if(a.mode)r[m++]=slot(x,y,a.mode);
     if(a.bridge)r[m++]=slot(x0,y0,l);
     check(m>0);
     for(int i=k;i<m;i++){int h=i;while(h&&r[h]<r[h-1]){swap(r[h],r[h-1]);--h;}}
     int u=X(r[0]),v=Y(r[0]);
     for(int i=0;i<m;i++){
       int z=X(r[i])-u,b=Y(r[i])-v;
       if(z>=8||abs(b)>=16){check(m>4);m=-1;break;}
       r[i]=slot(z,b,J(r[i]));
     }
     if(m<0)continue;
     Coeff *dest=nullptr;
     if(!mult&&m<=4)dest=&all[r];
     else {auto pos=all.find(r);if(pos!=all.end())dest=&pos->second;}
     if(!dest)continue;
     Z value=Z(factor)*a.dot*c;
     if(!mult&&m<=4){
       Z z=dest->v+value;check(z>=LLONG_MIN&&z<=LLONG_MAX);dest->v=I(z);
     }
     I target=mult?(mult*dest->c+dest->d):dest->c;
     if(target)table[{u,v}]+=value*target;
   }
 };
 for(int i=0;i<n;i++){
   int x=X(w[i]),y=Y(w[i]),j=J(w[i]);
   if(j<64)for(int s=0;s<6;s++){
     int t=slot(x+(s>=3?dx[s]:0),y+(s>=3?dy[s]:0),64+s%3);
     int bi=-1;for(int r=0;r<n;r++)if(w[r]==t)bi=r;
     act(x,y,s,i,bi);
   } else for(int a=0;a<=1;a++){
     int s=j-64,l=x+a*dx[s],h=y+a*dy[s];bool active=false;
     for(int t:w)if(t&&J(t)<64&&X(t)==l&&Y(t)==h)active=true;
     if(!active) act(l,h,s+3*a,-1,i);
   }
 }
}
Z run(int mult,I& rows,Z& D){
 map<pair<int,int>,Z> T;Z M=0;D=0;rows=0;
 // Insertion may rehash, but pointers and references to elements stay valid.
 vector<const Lookup*> list;list.reserve(all.size());
 for(auto& p:all)list.push_back(&p);
 for(auto ptr:list){
   const auto& [w,p]=*ptr;
   I c=mult?mult*p.c+p.d:p.c;
   if(!c)continue;
   rows++;Z g=Z(weight(w))*c*c;D+=g;
   for(int t:w)if(t&&X(t)==0&&J(t)==66)M+=g;
   scatter(w,c,mult,T);
 }
 Z sum=0;
 cout<<"trial "<<mult<<" "<<rows<<"\nD ";print(D);cout<<"\nM ";print(M);cout<<"\n";
 for(auto [p,c]:T)if(c){
    int x=p.first,y=p.second;check(T.at({-x,-y})==c);
    cout<<"shift "<<x<<" "<<y<<" ";print(c);cout<<"\n";sum+=c;
 }
 cout<<"N ";print(sum);cout<<endl;return sum;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare();all.reserve(1800000);string line;
 while(getline(cin,line)){
   istringstream f(line);I c;int x,y,j,n=0;Key w={};
   check(bool(f>>c)&&c&&abs(c)<=1000000);
   while(f>>x>>y>>j){
     check(n<8&&x>=0&&x<=4&&abs(y)<=4);
     w[n++]=slot(x,y,j);
   }
   check(n>0&&X(w[0])==0&&Y(w[0])==0);
   for(int i=1;i<n;i++)check(w[i-1]<w[i]&&(X(w[i])!=X(w[i-1])||Y(w[i])!=Y(w[i-1])||J(w[i])>=64));
   check(!all[w].c);all[w].c=c;
 }
 I rows;Z D;Z N=run(0,rows,D);
 check(rows==10026||rows==600000);
 const int mult=rows==10026?294:611;
 vector<Key> out;
 for(auto& [w,p]:all)if(length(w)<=4&&(p.c||p.v)){
    I g=weight(w);
    Z a=64*(N*g*p.c-D*p.v),b=D*g;
    Z z=2*a+b;
    // Floor division for both signs. Bound the result before narrowing.
    Z delta=z>=0?z/(2*b):-((-z+2*b-1)/(2*b));
    check(-1000000<=delta&&delta<=1000000);
    p.d=I(delta);
    if(p.d)out.push_back(w);
 }
 if(argc==2){
   ofstream f(argv[1]);sort(out.begin(),out.end());
   for(auto w:out){
     f<<all[w].d;
     for(int t:w)if(t)f<<' '<<X(t)<<' '<<Y(t)<<' '<<J(t);
     f<<'\n';
   }
 }
 cout<<"corrections "<<out.size()<<endl;
 run(mult,rows,D);
}
