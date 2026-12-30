// Recompute the same table from Gram matrices on one ring and all six
// incident bridges. grouping.h ends just before Piece in group.cpp.
#include "grouping.h"
struct Piece{
 Word outside;
 int local,a;
 int8_t m,x,y,l,r;
 int parity()const{return (abs(x)%2)*2+abs(y)%2;}
};
int scale(const Word& w,int p){
 int b=1;for(int t:w)if(t&&t%100<64){p--;b*=wt[t%100];}
 require(p>=0);while(p-->0)b*=6;return b;
}
map<array<int,7>,Z> C;
map<array<int,6>,Z> N;
map<array<int,5>,Z> D;
int rho[6][64][64];
// density on the active ring. The outgoing direction determines
// the facing bridge. Include both orderings for a missing-star match.
void record(const Piece& u,int l,int m,int a,int coeff){
 int j=u.local%64;
 for(int e:{0,2,3,5}){
   int d=rho[e][j][l];if(!d)continue;
   int h=dir[e].first<0;
   int r=(h?u.r:u.l);
   if((h?u.x:-u.x)!=r)continue;
   add(C[{h,u.parity(),r,e,dir[e].second-u.y,u.m,m}],Z(coeff)*d*u.a*a);
 }
}
struct Term{int a,m;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 init();
 for(int s=0;s<6;s++)for(int j=0;j<64;j++)for(int l=0;l<64;l++){
   int mask=(1<<s)|(1<<((s+1)%6));
   for(auto [u,a]:wave[j])for(auto [v,b]:wave[l])if(u==v){
     rho[s][j][l]+=(3*__builtin_popcount(mask&u)-1)*a*b;
   }
 }
 map<Word,Term> terms;vector<Piece> stars;stars.reserve(13000000);
 string line;
 while(getline(cin,line)){
   Word w={};istringstream f(line);int a;require(bool(f>>a)&&a&&abs(a)<=150000000);
   int x,y,j,m=0;set<Site> pts;
   int u=0,v=0,L=-128,R=-128;
   while(f>>x){
     require(bool(f>>y>>j)&&m<8);
     int t=label({x,y},j);w[m++]=t;
     auto Q=ends(t);
     for(auto p:Q)pts.insert(p);
     auto [X,Y]=Q.front();
     auto [i,k]=Q.back();
     int q=(j<64?occ[j]-1:1);
     u+=q*(X+i);v+=q*(Y+k);
     L=max(L,X+i);R=max(R,-X-i);
   }
   require(f.eof()&&m>0&&pos(w[0])==Site(0,0));
   for(int k=1;k<m;k++)require(w[k]>w[k-1]);
   L-=u;R+=u;
   require(abs(L)<=10&&abs(R)<=10&&pts.size()>=1&&pts.size()<=7);
   int n=pts.size();
   require(terms.emplace(w,Term{a,n}).second);
   int p=(abs(u)%2)*2+abs(v)%2;
   Z g=Z(scale(w,6))*a*a;
   add(D[{0,p,2*L,n,n}],g);
   add(D[{1,p,2*R,n,n}],g);
   for(int t:w)if(t%100==64||t%100==66){
     auto b=ends(t);auto [i,k]=b[0];auto [z,y]=b[1];
     for(int side:{0,1}){
       int r=side?R:L;
       if((side?-1:1)*(i+z-u)!=r)continue;
       int e=(side?(i<z?0:5):(i<z?3:2));
       add(C[{side,p,r,e+6,k+y-v,n,n}],g);
     }
   }
   for(auto z:pts){
      Piece s={};s.a=a;s.m=n;s.l=L;s.r=R;
      require(abs(u-2*z.first)<100&&abs(v-2*z.second)<100);
      s.x=u-2*z.first;s.y=v-2*z.second;
      int h=0;
      for(int t:w)if(t){
        int r=t%100;auto V=ends(t);
        if(V[0]==z&&r<64)s.local+=r;
        else if(r>=64&&(V[0]==z||V[1]==z)){
          Site d=(V[0]==z?V[1]:V[0])-z;
          int b=find(dir,dir+6,d)-dir;require(b<6);
          s.local+=64<<b;
        }else s.outside[h++]=label(V[0]-z,r);
      }
      require(s.local>0&&s.local<4096);
      stars.push_back(s);
   }
 }
 require(terms.size()==2475348);
 sort(stars.begin(),stars.end(),[](const Piece&a,const Piece&b){return a.outside<b.outside;});
 for(size_t i=0,j;i<stars.size();i=j){
   j=i+1;while(j<stars.size()&&stars[j].outside==stars[i].outside)j++;
   require(j-i<=4096);
   int ext=scale(stars[i].outside,5);
   bool checked=false;Term ref={};
   for(size_t r=i;r<j;r++){
      auto& s=stars[r];
      if(s.local<64&&occ[s.local]==1&&s.outside[0]){
        if(!checked){
          checked=true;
          Word k=s.outside;auto z=pos(k[0]);
          for(auto &t:k)if(t)t=label(pos(t)-z,t%100);
          auto it=terms.find(k);
          if(it!=terms.end())ref=it->second;
        }
        if(ref.a)record(s,0,ref.m,ref.a,2*ext);
      }
      for(size_t l=i;l<j;l++){
        auto& t=stars[l];
        if((s.local>>6)==(t.local>>6)){
          Piece u=s;
          u.l=max(s.l,t.l);u.r=max(s.r,t.r);
          record(u,t.local%64,t.m,t.a,ext);
        }
        int b=gram[s.local][t.local];if(!b)continue;
        int x=t.x-s.x,y=t.y-s.y;
        int e=find(dir,dir+6,Site{x,y})-dir;
        require(e<6||(!x&&!y));
        Z g=Z(ext)*b*s.a*t.a;
        add(N[{0,s.parity(),e,max(2*s.l,2*t.l+x),s.m,t.m}],g);
        add(N[{1,s.parity(),e,max(2*s.r,2*t.r-x),s.m,t.m}],g);
      }
   }
 }
 auto emit=[](const auto &table,char kind){
    for(const auto& [t,z]:table)if(z){cout<<kind;for(int k:t)cout<<" "<<k;cout<<" "<<str(z)<<"\n";}
 };
 emit(D,'D');emit(N,'N');emit(C,'C');
}
