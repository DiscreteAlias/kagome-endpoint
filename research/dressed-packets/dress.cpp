// Select and dress a trial. This file is not used to check its energy.
#include "core.h"

// Adapted from scatter.cpp. Emit the coefficients of 24H in the unnormalized basis.
template<class F> void emit(const Key& w,F consume){
 int n=length(w);

 auto act=[&](int x,int y,int s,int ri,int bi){
   int j=ri<0?0:J(w[ri]);
   int x0=x+(s>=3?dx[s]:0),y0=y+(s>=3?dy[s]:0),l=64+s%3;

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
     consume(r,I(a.dot)*(12/W[a.mode]));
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


struct Trial{I amp=0,diag=0,grad=0;};
unordered_map<Key,Trial,Hash> work;
using Rank=pair<Z,Key>;
I allow(const Key& w){
 int changed=0;
 set<pair<int,int>> pts;
 for(int t:w)if(t){
    int x=X(t),y=Y(t),j=J(t);
    pts.emplace(x,y);
    if(j<64)changed++;
    else pts.emplace(x+dx[j-64],y+dy[j-64]);
 }
 return changed<=5 && pts.size()<=7;
}
void apply(){
 for(auto &[k,v]:work){v.grad=0;v.diag=0;}
 for(auto &[k,v]:work){
   if(!v.amp) continue;
   emit(k,[&](const Key&r,I a){
      auto it=work.find(r);
      if(it==work.end())return;
      it->second.grad+=a*v.amp;
      if(k==r)v.diag+=a;
   });
 }
}
void score(){
 Z d=0,n=0; I maxc=0;
 for(auto &[k,v]:work)if(v.amp){
   I u=weight(k);
   d+=Z(u)*v.amp*v.amp;n+=Z(u)*v.grad*v.amp;
   maxc=max(maxc,abs(v.amp));
 }
 cerr<<setprecision(15)<<"energy "<<double(n)/double(d)/24<<" max "<<maxc<<" size "<<work.size()<<"\n";
}
int main(int argc,char** argv){
 check(argc==4);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 prepare();
 work.reserve(6000000);
 string line;
 while(getline(cin,line)){
    istringstream f(line);int c,x,y,j,n=0;Key w={};check(bool(f>>c)&&c!=0);
    while(f>>x){check(bool(f>>y>>j)&&n<8);w[n++]=slot(x,y,j);}
    check(work.emplace(w,Trial{c}).second);
 }
 check(work.size()==1765390);
 vector<Key> parents;
 for(auto &[k,v]:work)if(abs(v.amp)>=atoll(argv[1]))parents.push_back(k);
 cerr<<"parents "<<parents.size()<<"\n";
 for(auto &k:parents)emit(k,[&](const Key&r,I){work.try_emplace(r);});
 cerr<<"candidates incl starting "<<work.size()<<"\n";
 apply();score();
 vector<Rank> R;
 for(auto &[k,v]:work)if(!v.amp&&v.grad&&allow(k)){
   R.emplace_back(Z(v.grad)*v.grad*weight(k),k);
 }
 size_t keep=min(R.size(),size_t(atoll(argv[2])));
 sort(R.rbegin(),R.rend());
 cerr<<"allowed "<<R.size()<<" keep "<<keep<<"\n";
 for(size_t i=0;i<keep;i++){
   auto &k=R[i].second;auto &v=work.at(k);I diag=0;
   emit(k,[&](const Key&r,I a){if(k==r)diag+=a;});
   check(diag>4);v.amp=-v.grad/diag;
 }
 R={};
 for(auto it=work.begin();it!=work.end();)if(!it->second.amp)it=work.erase(it);else ++it;
 for(int j=0;j<atoi(argv[3]);j++){
   apply();score();
   for(auto &[k,v]:work)if(v.amp){
     check(v.diag>4);
     v.amp-=(v.grad-303*v.amp/100)*2/(3*v.diag);
   }
 }
 vector<Key> out;
 for(auto &[k,v]:work)if(v.amp)out.push_back(k);
 sort(out.begin(),out.end());
 for(auto &k:out){
   I c=work.at(k).amp;
   check(abs(c)<=150000000);
   cout<<c;for(int t:k)if(t)cout<<" "<<X(t)<<" "<<Y(t)<<" "<<J(t);
   cout<<"\n";
 }
 return 0;
}
