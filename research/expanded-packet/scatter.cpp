// Direct triangle action and matching on translation classes.
// Adapted from research/corrected-packets/packet.cpp, DiscreteAlias/kagome-endpoint 428edd2.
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
struct Coeff {int c=0, marks=0;};
unordered_map<Key,Coeff,Hash> all;
int length(const Key& w){int n=0;while(n<8&&w[n])n++;return n;}
I weight(const Key& w){
 int q=0,r=0;I a=46656;
 for(int t:w)if(t){
   int j=J(t);if(j>=64)q++;else{q+=popu[j]-1;r++;check(a%6==0);a=(a/6)*W[j];}
 }
 check(q==1&&r<=5&&a<=1492992);
 return a;
}
void scatter(const Key& w,I c,int marks,map<array<int,4>,Z>& table){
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
       if(z>=8||abs(b)>=16){m=-1;break;}
       r[i]=slot(z,b,J(r[i]));
     }
     if(m<0)continue;
     auto it=all.find(r);
     if(it!=all.end()){
        auto& entry=table[{marks,it->second.marks,u,v}];
        check(!__builtin_add_overflow(entry,Z(factor)*a.dot*c*it->second.c,&entry));
     }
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

int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare();all.reserve(2000000);string line;
 map<int,Z> norms;
 while(getline(cin,line)){
   istringstream f(line);int c,x,y,j,n=0;Key w={};
   check(bool(f>>c)&&c&&abs(c)<=150000000);
   set<pair<int,int>> pts;
   while(f>>x){
     check(bool(f>>y>>j)&&n<8&&x>=0&&x<8&&abs(y)<16);
     w[n++]=slot(x,y,j);pts.insert({x,y});
     if(j>=64)pts.insert({x+dx[j-64],y+dy[j-64]});
   }
   check(f.eof()&&n>0&&X(w[0])==0&&Y(w[0])==0);
   for(int i=1;i<n;i++)check(w[i-1]<w[i]&&(X(w[i])!=X(w[i-1])||Y(w[i])!=Y(w[i-1])||J(w[i])>=64));
   int t=pts.size();check(1<=t&&t<=7);
   check(all.emplace(w,Coeff{c,t}).second);
   norms[t]+=Z(weight(w))*c*c;
 }
 map<array<int,4>,Z> table;
 for(const auto &u:all)scatter(u.first,u.second.c,u.second.marks,table);
 cout<<"rows "<<all.size()<<"\n";
 for(auto [m,z]:norms){cout<<"D "<<m<<" ";print(z);cout<<"\n";}
 for(auto [t,z]:table)if(z){
    cout<<"N";for(auto j:t)cout<<" "<<j;cout<<" ";print(z);cout<<"\n";
 }
}
