// Exact cutoff-two contact calculation.  GNU C++17, no external libraries.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

using i64 = int64_t;
using Wide = __int128;
using Matrix = vector<vector<int>>;
void check(bool ok) { if(!ok) throw runtime_error("cutoff-two check failed"); }
int pop(int x) { return __builtin_popcount(x); }

struct Mode {
    int particles = 0;
    int norm = 0;
    vector<pair<int,int>> bare; // spin mask, integer coefficient
};
array<Mode,64> mode;
void basis() {
    // Mode 0 is the alternating reference. Mode 1 is the vacuum.
    int vectors[6][6] = {
        {1,-1,1,-1,1,-1}, {1,1,1,1,1,1},
        {2,1,-1,-2,-1,1}, {0,1,1,0,-1,-1},
        {2,-1,-1,2,-1,-1}, {0,1,-1,0,1,-1}
    };
    mode[1].bare = {{0,1}};
    for(int j=0;j<6;j++) for(int i=0;i<6;i++)
        if(vectors[j][i]) mode[j ? 1<<j : 0].bare.emplace_back(1<<i,vectors[j][i]);
    for(int j=0;j<64;j++) {
        if(pop(j)>=2) mode[j].bare = {{j,1}};
        auto& a=mode[j];
        for(auto [r,c]:a.bare) { a.particles=pop(r); a.norm+=c*c; }
        check(a.norm>0 && a.norm<=12);
        for(auto [r,c]:a.bare) check(a.particles==pop(r));
        for(int k=0;k<j;k++) {
            int v=0;
            for(auto [r,c]:a.bare) for(auto [s,d]:mode[k].bare) if(r==s) v+=c*d;
            check(v==0);
        }
    }
}

// Bits 0..5 and 6..11 hold the two rings, each rotated so its facing
// edge is 0,1.  Bit 12 is the shared bridge. Other bridges are empty.
// The diagonal of 2H is j^2 on an occupation-j triangle.
template<class Emit>
void triangles(int configuration,int rings,Emit emit) {
    for(int h=0;h<rings;h++) for(int d=0;d<6;d++) {
        int mask=(1<<(6*h+d))|(1<<(6*h+(d+1)%6));
        if(d==0 && rings==2) mask |= 1<<12;
        int j=pop(mask&configuration);
        emit(configuration,40*j*j); // 80 H
        int filled=mask&configuration, empty=mask^filled;
        for(int s=filled;s;s&=s-1) for(int t=empty;t;t&=t-1)
            emit(configuration^(s&-s)^(t&-t),40);
    }
}

struct Form {
    Matrix a; // 80 times adjusted energy in an orthogonal integer basis
    vector<int> norm;
    explicit Form(int n):a(n,vector<int>(n)),norm(n) {}
    int size() const {return norm.size();}
    void validate() const {
        for(int i=0;i<size();i++) {
            check(1<=norm[i] && norm[i]<=12);
            for(int j=0;j<size();j++) check(a[i][j]==a[j][i]);
        }
    }
};

Form singleton() {
    Form q(20);
    map<int,int> id;
    for(int j=0;j<64;j++) if(pop(j)==3) { int n=id.size(); id.emplace(j,n); }
    check(id.size()==20);
    for(auto [r,i]:id) {
        q.norm[i]=1;
        triangles(r,1,[&](int out,int v){q.a[i][id.at(out)]+=v;});
        // Subtract 80*(5/4)*sum L_d^* L_d where 2L_d removes at either site.
        for(int d=0;d<6;d++) {
            int mask=(1<<d)|(1<<((d+1)%6));
            for(int s=mask&r;s;s&=s-1) {
                int vacant=r^(s&-s);
                for(int t=mask&~vacant;t;t&=t-1)
                    q.a[i][id.at(vacant|(t&-t))]-=25;
            }
        }
    }
    q.validate();
    return q;
}

Form contact() {
    Form q(675);
    // Put the reflection-invariant pair of opposite pairs last.
    using Word=array<int,3>;
    Word axis{0,36,36};
    vector<Word> w;
    for(int z=0;z<=1;z++) for(int r=0;r<64;r++) for(int s=0;s<64;s++) {
        if(!z && (!r||!s)) continue;
        if(mode[r].particles+mode[s].particles+z!=4) continue;
        if(Word{z,r,s}!=axis) w.push_back({z,r,s});
    }
    w.push_back(axis);
    check(w.size()==675);
    map<int,vector<pair<int,int>>> components;
    for(int i=0;i<q.size();i++) {
        auto [z,r,s]=w[i];
        q.norm[i]=mode[r].norm*mode[s].norm;
        // P counts occupied-bridge states having a reference endpoint.
        // Both endpoints cannot be references at total particle count four.
        if(z && (!r||!s)) q.a[i][i]-=64*q.norm[i];
        for(auto [b,c]:mode[r].bare) for(auto [f,g]:mode[s].bare)
            components[b|(f<<6)|(z<<12)].emplace_back(i,c*g);
    }
    for(auto& [bits,amplitude]:components) {
        triangles(bits,2,[&](int target,int h){
            auto it=components.find(target);
            if(it==components.end()) return;
            for(auto [i,a]:amplitude) for(auto [j,b]:it->second)
                q.a[i][j]+=h*a*b;
        });
    }
    q.validate();
    return q;
}

// One-sided integer Schur steps. direction=-1 tests a lower bound.
// direction=+1 tests for a negative vector in the last pivot.
void test(const Form& q,int numerator,bool omit_last,int direction) {
    const i64 unit=10000000000000000LL;
    constexpr int denominator=100000000;
    int n=q.size()-(omit_last?1:0);
    vector<vector<i64>> a(n,vector<i64>(n));
    auto narrow=[](Wide x) {
        check(x>-(Wide(1)<<62) && x<(Wide(1)<<62));
        return i64(x);
    };
    for(int i=0;i<n;i++) for(int j=i;j<n;j++) {
        Wide v=Wide(q.a[i][j])*(unit/80);
        if(i==j) v-=Wide(numerator)*q.norm[i]*(unit/denominator);
        a[i][j]=narrow(v);
    }
    for(int k=0;k<n-1;k++) {
        i64 pivot=a[k][k];
        check(pivot>0);
        for(int i=k+1;i<n;i++) {
            if(a[k][i]) for(int j=i;j<n;j++) if(a[k][j])
                a[i][j]=narrow(Wide(a[i][j])-Wide(a[k][i])*a[k][j]/pivot);
            // Each truncation errs by <1 in either direction.
            a[i][i]=narrow(Wide(a[i][i])+direction*(n-k-1));
        }
    }
    if(direction<0) check(a.back().back()>0);
    else check(direction==1 && a.back().back()<0);
    cout<<"PASS order "<<n<<" shift "<<numerator<<"/"<<denominator
        <<" sign "<<(direction<0 ? "positive" : "negative direction")<<'\n';
}

int main() {
    basis();
    test(singleton(),77000000,false,-1);
    auto q=contact();
    test(q,77000000,true,-1);
    test(q,73047185,false,-1);
    test(q,73047186,false,+1);
}
