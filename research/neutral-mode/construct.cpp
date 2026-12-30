// Integer proposal only. Two independent codes evaluate the final energy.
#include "core.h"
#include "generate.h"

bool inside(const Key& w){
 if(!allow(w))return false;
 for(int t:w)if(t && (X(t)>6 || abs(Y(t))>6 || abs(X(t)+Y(t))>6))return false;
 return true;
}

void step(int next,int iterations){
 vector<Rank> ranks;
 for(auto &[w,v]:work)if(v.amp)
    ranks.emplace_back(Z(v.amp)*v.amp*weight(w),w);
 sort(ranks.rbegin(),ranks.rend());
 if(ranks.size()>36000)ranks.resize(36000);
 unordered_map<Key,I,Hash> proposals;
 for(auto &[z,w]:ranks){
    I b=work.at(w).amp;
    emit(w,[&](const Key&r,I c){
        if(!work.count(r))proposals[r]+=c*b;
    });
 }
 ranks.clear();
 for(auto &[w,y]:proposals)if(y && inside(w))
    ranks.emplace_back(Z(y)*y*weight(w),w);
 sort(ranks.rbegin(),ranks.rend());
 int n0=work.size();
 for(auto &[z,w]:ranks){
    if(int(work.size())>=next)break;
    work.emplace(w,Trial{});
 }
 ranks={};proposals={};
 vector<Key> keys;
 for(auto &[w,v]:work)keys.push_back(w);
 sort(keys.begin(),keys.end());
 int n=keys.size();
 for(int i=0;i<n;i++)work.at(keys[i]).grad=i;
 vector<vector<pair<int,int>>> rows(n);
 vector<I> a(n),diag(n),grad(n);
 for(int i=0;i<n;i++){
    Key w=keys[i];
    a[i]=work.at(w).amp;
    emit(w,[&](const Key&r,I c){
       auto it=work.find(r);if(it==work.end())return;
       int j=it->second.grad;
       if(i==j)diag[i]+=c;
       else rows[j].push_back({i,int(c)});
    });
    check(diag[i]>0);
 }
 for(int it=0;it<=iterations;it++){
    for(int j=0;j<n;j++){
       I val=a[j]*diag[j];
       for(auto [i,c]:rows[j])val+=a[i]*c;
       grad[j]=val;
    }
    if(it==iterations)break;
    I peak=0;
    for(int i=0;i<n;i++){
       // Half a diagonally scaled step with shift 1.2 in 24H.
       a[i]-=(5*grad[i]-6*a[i])/(10*diag[i]);
       peak=max(peak,abs(a[i]));
    }
    check(peak>0);
    if(it%10==9 || it+1==iterations)
       for(auto& x:a)x=I(Z(x)*100000000/peak);
 }
 Z top=0,bot=0;
 for(int i=0;i<n;i++){
    work.at(keys[i]).amp=a[i];
    Z t=Z(weight(keys[i]))*a[i];
    top+=t*grad[i];bot+=t*a[i];
 }
 cerr<<n0<<" -> "<<n<<" quotient "<<setprecision(12)<<double(top)/double(bot)/24<<"\n";
}
int main(){
 prepare();
 for(int j=1;j<=5;j++){
    Key w={};w[0]=slot(0,0,1<<j);
    work[w].amp=9000000*(2*j-5);
 }
 for(auto [n,it]:vector<pair<int,int>>{{100,30},{2000,30},{12000,40},{40000,60},{110000,90},{240000,100},{400000,120}})step(n,it);
 vector<Key> keys;
 for(auto &[w,v]:work)if(v.amp)keys.push_back(w);
 sort(keys.begin(),keys.end());
 for(auto &w:keys){
   cout<<work.at(w).amp;
   for(int t:w)if(t)cout<<" "<<X(t)<<" "<<Y(t)<<" "<<J(t);
   cout<<"\n";
 }
}
