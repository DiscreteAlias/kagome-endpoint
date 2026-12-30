// Adapt ../overlap/seam.cpp to keep the outer column test at span three.
// modes.h is the part above main of ../expanded-packet/scatter.cpp.
#include "modes.h"
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);prepare();
 // C[s][j][l] = <mode j | L_s* L_s | mode l>, L_s removes a
 // particle from either of the two sites facing the bridge in direction s.
 int C[6][64][64]={};
 for(int s:{0,5})for(int j=0;j<64;j++)for(int l=0;l<64;l++){
    int z=0;
    for(auto a:action[s][j][0])if(a.bridge)
       for(auto b:action[s][l][0])if(b.bridge&&a.mode==b.mode)
         z+=a.dot*b.dot*(12/W[a.mode]);
    check(z%12==0);C[s][j][l]=z/12;
    check((j&&l)||!z);
    // Independent identity at b=0: 2H = L*L + n(n-1).
    int mask=(1<<s)|(1<<((s+1)%6));
    int direct=(j==l&&(j&mask)==mask)? -2:0;
    for(auto a:action[s][j][0])if(!a.bridge&&a.mode==l)direct+=a.dot;
    check(C[s][j][l]==direct);
 }
 map<pair<int,int>,Z> table,paired,mass;
 string line;int count=0;
 while(getline(cin,line)){
    istringstream f(line);int c,x,y,j,n=0;Key w={};
    set<pair<int,int>> marks;
    check(bool(f>>c)&&c&&abs(c)<=150000000);
    while(f>>x){
       check(bool(f>>y>>j)&&n<8&&x>=0&&x<8&&abs(y)<16);
       w[n++]=slot(x,y,j);marks.emplace(x,y);
       if(j>=64)marks.emplace(x+dx[j-64],y+dy[j-64]);
    }
    check(f.eof()&&n&&X(w[0])==0&&Y(w[0])==0);
    for(int i=1;i<n;i++)check(w[i-1]<w[i]&&(X(w[i])!=X(w[i-1])||Y(w[i])!=Y(w[i-1])||J(w[i])>=64));
    int m=marks.size(),r=marks.rbegin()->first-marks.begin()->first;
    check(1<=m&&m<=7&&0<=r&&r<=4);
    if (r<=1) check(all.emplace(w,Coeff{c,m}).second);
    count++;
 }
 // A path into sectors with both packets feeding the seam. The left
 // inner ring has two particles. Contract the first activation onto mode 2.
 long long amplitude=0;int spectator=0;
 for(int j=1;j<64;j++)if(popu[j]==2){
    Key t={}; t[0]=slot(0,0,1);t[1]=slot(0,0,64);t[2]=slot(0,0,65);
    t[3]=slot(0,1,1);t[4]=slot(1,0,j);
    auto it=all.find(t);if(it==all.end())continue;
    check(it->second.marks==3);
    if(j==3)spectator=it->second.c;
    for(auto a:action[0][j][0])if(a.bridge&&a.mode==2)
       amplitude+=I(it->second.c)*a.dot;
 }
 check(spectator&&amplitude);
 for(auto &[w,a]:all){
    int lo=0,hi=0;
    for(int t:w)if(t){
       hi=max(hi,X(t));if(J(t)<64)continue;
       int x=X(t)+dx[J(t)-64];lo=min(lo,x);hi=max(hi,x);
    }

    check(hi-lo<=1);
    // The first marked column lo can be -1 if bit 66 reaches outside.
    // All bridges touching lo start there, except label 66 from lo+1.
    int r=0,tot=0;
    for(int t:w)if(t&&(X(t)==lo||(J(t)==66&&X(t)==lo+1))){
       if(J(t)>=64)tot++;
       else {tot+=popu[J(t)]-1;r++;}
    }
    int typ=(tot==1&&r<=1);
    mass[{typ,a.marks}]+=Z(weight(w))*a.c*a.c;
    if(hi==lo)continue;

    for(int i=0;i<8&&w[i];i++)if(X(w[i])==hi&&J(w[i])<64){
       int j=J(w[i]);I g=weight(w);
       check(g%W[j]==0);
       for(int s:{0,5}){
          int mask=(1<<s)|(1<<((s+1)%6));
          if((j&mask)==mask){
             Z val=Z(g)*2*a.c*a.c;
             Z &sum=paired[{typ,a.marks}];check(!__builtin_add_overflow(sum,val,&sum));
          }
       }
       for(int l=1;l<64;l++){
          int z=C[0][j][l]+C[5][j][l];if(!z)continue;
          Key t=w;t[i]+=l-j;
          auto it=all.find(t);if(it==all.end())continue;
          check(a.marks==it->second.marks);
          Z val=Z(g/W[j])*z*a.c*it->second.c;
          Z &sum=table[{typ,a.marks}];check(!__builtin_add_overflow(sum,val,&sum));
       }
    }
 }
 cout<<"rows "<<count<<"\n"<<"path "<<amplitude<<" "<<spectator<<"\n";
 for(auto [t,u]:mass){Z z=table[t];print(u); cout<<" ";cout<<t.first<<" "<<t.second<<" ";print(z);cout<<" ";print(paired[t]);cout<<"\n";}
}
