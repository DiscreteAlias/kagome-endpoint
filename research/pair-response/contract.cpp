// Read the 2,475,348 rows and sum the contractions for two packets
// separated by their common charge midpoint in the first coordinate.
// core.h is the part of research/expanded-packet/scatter.cpp before main.
#include "core.h"
struct Table{
 Z z[8][8]={};
 void add(int i,int j,Z a){
   check(!__builtin_add_overflow(z[i][j],a,&z[i][j]));
 }
 void emit(const string& lead)const{
   for(int i=1;i<=7;i++)for(int j=1;j<=7;j++)if(z[i][j]){
     cout<<lead<<" "<<i<<" "<<j<<" ";print(z[i][j]);cout<<"\n";
   }
 }
};
struct Row{
 int c;
 int8_t m,u,v,p,lo,hi;
};
unordered_map<Key,Row,Hash> rows;
const int R=24;
Table jump[2][4][7][2*R+1];
map<array<int,5>,Table> contact;
map<array<int,3>,Table> norms;
int parity(int u,int v){return 2*((u%2+2)%2)+(v%2+2)%2;}
Row analyze(const Key &w,int c){
 int u=0,v=0,lo=1000,hi=-1000;
 set<pair<int,int>> marks;
 for(int t:w)if(t){
   int a=X(t),b=Y(t),j=J(t);
   marks.emplace(a,b);
   int x=2*a,y=2*b,r;
   if(j>=64){
     marks.emplace(a+dx[j-64],b+dy[j-64]);
     x+=dx[j-64];y+=dy[j-64];r=1;
   }else r=popu[j]-1;
   u+=x*r;v+=y*r;
   lo=min(lo,x);hi=max(hi,x);
 }
 check(abs(u)<=64&&abs(v)<=64&&marks.size()>=1&&marks.size()<=7);
 check(abs(u-lo)<=10&&abs(hi-u)<=10);
 return {c,(int8_t)marks.size(),(int8_t)u,(int8_t)v,(int8_t)parity(u,v),(int8_t)(u-lo),(int8_t)(hi-u)};
}
// Elements of 3(n_s+n_{s+1})-1 on a ring, in the unscaled basis.
int density[6][64][64];
void init_density(){
 int A[64][64]={};
 const int f[][6]={{1,-1,1,-1,1,-1},{1,1,1,1,1,1},{2,1,-1,-2,-1,1},
    {0,1,1,0,-1,-1},{2,-1,-1,2,-1,-1},{0,1,-1,0,1,-1}};
 for(int j=0;j<6;j++)for(int r=0;r<6;r++)A[j?1<<j:0][1<<r]=f[j][r];
 A[1][0]=1;
 for(int j=3;j<64;j++)if(j&(j-1))A[j][j]=1;
 for(int s=0;s<6;s++){
   const int mask=(1<<s)|(1<<((s+1)%6));
   for(int j=0;j<64;j++)for(int l=0;l<64;l++)for(int m=0;m<64;m++){
     density[s][j][l]+=A[j][m]*A[l][m]*(3*__builtin_popcount(m&mask)-1);
   }
   check(density[s][0][0]==0);
 }
}
// Reanchor a candidate target with n entries. All nonzero matches
// contribute, including matches in another translate of the input list.
template<class F> void match(Key r,int n,F consume){
 check(n>=1);
 int u=X(r[0]),v=Y(r[0]);
 for(int i=0;i<n;i++){
   int a=X(r[i])-u,b=Y(r[i])-v;
   if(a>=8||abs(b)>=16)return;
   r[i]=slot(a,b,J(r[i]));
 }
 auto it=rows.find(r);
 if(it!=rows.end())consume(it->second,u,v);
}
// Scatter all transitions, retaining the change of signed center
// and the strongest of the two required strict support inequalities.
void collect(const Key& w,const Row& a){
 const int n=length(w);const I g=weight(w);
 Z norm=Z(g)*a.c*a.c;
 norms[{0,a.p,2*a.hi}].add(a.m,a.m,norm);
 norms[{1,a.p,2*a.lo}].add(a.m,a.m,norm);
 auto act=[&](int x,int y,int s,int ri,int bi){
   int j=ri<0?0:J(w[ri]);
   int x0=x+(s>=3?dx[s]:0),y0=y+(s>=3?dy[s]:0),l=64+s%3;
   check(g%W[j]==0);
   Z factor=Z(g/W[j])*a.c;
   Key t={};int k=0;
   for(int i=0;i<n;i++)if(i!=ri&&i!=bi)t[k++]=w[i];
   for(auto h:action[s][j][bi>=0]){
     if(k+(h.mode!=0)+h.bridge>8)continue;
     int m=k;Key r=t;
     if(h.mode)r[m++]=slot(x,y,h.mode);
     if(h.bridge)r[m++]=slot(x0,y0,l);
     for(int i=k;i<m;i++){int z=i;while(z&&r[z]<r[z-1]){swap(r[z],r[z-1]);--z;}}
     match(r,m,[&](const Row& b,int u,int v){
       int du=b.u+2*u-a.u,dv=b.v+2*v-a.v;
       int change=h.bridge-(bi>=0);
       check(du==change*dx[s]&&dv==change*dy[s]);
       int e=change==0?6:(change==1?s:(s+3)%6);
       int kl=max(2*a.hi,2*b.hi+du);
       int kr=max(2*a.lo,2*b.lo-du);
       check(abs(kl)<=R&&abs(kr)<=R);
       Z z=factor*h.dot*b.c;
       jump[0][a.p][e][R+kl].add(a.m,b.m,z);
       jump[1][a.p][e][R+kr].add(a.m,b.m,z);
     });
   }
 };
 for(int i=0;i<n;i++){
   int x=X(w[i]),y=Y(w[i]),j=J(w[i]);
   if(j<64)for(int s=0;s<6;s++){
     int t=slot(x+(s>=3?dx[s]:0),y+(s>=3?dy[s]:0),64+s%3);
     int bi=-1;for(int r=0;r<n;r++)if(w[r]==t)bi=r;
     act(x,y,s,i,bi);
     if(!dx[s])continue;
     int side=(dx[s]>0?0:1),h=side?a.lo:a.hi;
     if((2*x-a.u)*dx[s]!=h)continue;
     for(int l=0;l<64;l++){
       int d=density[s][j][l];if(!d)continue;
       Key r=w;int m=n;
       if(l)r[i]=slot(x,y,l);
       else{
         for(int k=i;k+1<n;k++)r[k]=r[k+1];
         r[--m]=0;
         d*=2; // The direction starting from a reference ring is skipped.
       }
       check(g%W[j]==0);
       match(r,m,[&](const Row& b,int u,int v){
         check(b.u+2*u==a.u&&b.v+2*v==a.v&&b.p==a.p);
         check((side?b.lo:b.hi)<=h);
         contact[{side,a.p,h,s,2*y+dy[s]-a.v}].add(a.m,b.m,Z(g/W[j])*a.c*d*b.c);
       });
     }
   } else for(int iend=0;iend<=1;iend++){
     int s=j-64,l=x+iend*dx[s],h=y+iend*dy[s];bool active=false;
     for(int t:w)if(t&&J(t)<64&&X(t)==l&&Y(t)==h)active=true;
     if(!active)act(l,h,s+3*iend,-1,i);
     if(iend||!dx[s])continue;
     for(int side:{0,1}){
       int b=side?a.lo:a.hi;
       if((2*x+dx[s]-a.u)*(side?-1:1)!=b)continue;
       int f=((dx[s]>0)==(side==1)?s:s+3);
       contact[{side,a.p,b,6+f,2*y+dy[s]-a.v}].add(a.m,a.m,norm);
     }
   }
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare();init_density();rows.reserve(2500000);string line;
 while(getline(cin,line)){
   istringstream f(line);int c,x,y,j,n=0;Key w={};
   check(bool(f>>c)&&c&&abs(c)<=150000000);
   while(f>>x){
     check(bool(f>>y>>j)&&n<8&&x>=0&&x<8&&abs(y)<16);
     w[n++]=slot(x,y,j);
   }
   check(f.eof()&&n>0&&X(w[0])==0&&Y(w[0])==0);
   for(int i=1;i<n;i++)check(w[i-1]<w[i]&&(X(w[i])!=X(w[i-1])||Y(w[i])!=Y(w[i-1])||J(w[i])>=64));
   check(rows.emplace(w,analyze(w,c)).second);
 }
 check(rows.size()==2475348);
 for(auto& [w,a]:rows)collect(w,a);
 for(auto& [t,T]:norms){
   string out="D";for(int k:t)out+=" "+to_string(k);T.emit(out);
 }
 for(int h:{0,1})for(int p=0;p<4;p++)for(int s=0;s<=6;s++)for(int k=-R;k<=R;k++){
   jump[h][p][s][k+R].emit("N "+to_string(h)+" "+to_string(p)+" "+to_string(s)+" "+to_string(k));
 }
 for(auto& [t,T]:contact){
   string out="C";for(int k:t)out+=" "+to_string(k);T.emit(out);
 }
}
