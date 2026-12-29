// Adapted from research/corrected-packets/periodic.cpp, DiscreteAlias/kagome-endpoint 428edd2.
// Direct orbit sums, including coincident translates on the small quotients.
#define main plane_main
#include "group.cpp"
#undef main

Site fine(Site p){return {p.first-p.second,p.first+2*p.second};}
int mod(int a,int L){return (a%L+L)%L;}
int key(Site p,int L){return mod(p.first,L)*L+mod(p.second,L);}
struct Block {
 Word out;
 int a;
 unsigned short loc,m;
 bool operator<(const Block &b) const {return out<b.out;}
};

void quotient(const map<Word,int>&terms,int L){
 vector<Block> blocks;
 blocks.reserve(6*terms.size());
 int diameter=0,skipped=0,n=0;
 for(auto&[w,co]:terms){
  long long c=co;if(!c)continue;
  require(abs(c)<=150000000);
  set<int> ring,bridges;
  map<int,Site> points;
  bool ok=true;
  int charge=0;
  Site lo{999,999},hi{-999,-999};
  for(int t:w)if(t){
   int j=t%100;
   charge+=j<64?occ[j]-1:1;
   int u=key(fine(pos(t)),L);
   ok &= j<64?ring.insert(u).second:bridges.insert(u*100+j).second;
   for(Site b:ends(t)){
    Site q=fine(b);
    lo.first=min(lo.first,q.first);lo.second=min(lo.second,q.second);
    hi.first=max(hi.first,q.first);hi.second=max(hi.second,q.second);
    points[key(q,L)]=q;
   }
  }
  diameter=max({diameter,hi.first-lo.first,hi.second-lo.second});
  require(charge==1&&ring.size()<=5);
  if(!ok){skipped++;continue;}
  n++;
  for(auto [u,p]:points){
   Block b={};b.a=c;b.m=points.size();
   int r=0,loc=0;
   for(int t:w)if(t){
    int j=t%100;
    Site q=fine(pos(t))-p;
    int a=key(q,L);
    if(j<64&&a==0)loc+=j;
    else if(j>=64&&a==0)loc+=64<<(j-64);
    else if(j>=64&&key(q+fine(dir[j-64]),L)==0)loc+=64<<(j-64+3);
    else b.out[r++]=100*a+j;
   }
   require(loc>0&&loc<4096&&b.m>=1&&b.m<=16);
   sort(b.out.begin(),b.out.begin()+r);
   b.loc=loc;
   blocks.push_back(b);
  }
 }
 sort(blocks.begin(),blocks.end());
 Z N=0,D[17]={};
 constexpr int lcm16=720720;
 Z pairs=0,positive=0,negative=0;
 for(size_t i=0,j;i<blocks.size();i=j){
  j=i+1;while(j<blocks.size()&&blocks[j].out==blocks[i].out)j++;
  auto ext=scale(blocks[i].out,5);
  for(size_t r=i;r<j;r++)for(size_t s=i;s<j;s++){
   auto&u=blocks[r];auto&v=blocks[s];
   Z z=Z(ext)*u.a*v.a;
   add(N,z*gram[u.loc][v.loc]);
   if(u.loc==v.loc){
    require(u.m==v.m);
    Z term=z*wt[u.loc%64];
    add(D[u.m],term);
    // Count a coincident pair once, but keep both ordered norm terms.
    // Each pair is seen once per active center of the common word.
    if(r<s){
     int factor=lcm16/u.m;
     pairs+=factor;
     if(term>0)add(positive,2*term*factor);
     else add(negative,2*term*factor);
    }
   }
  }
 }
 Z W=0;
 for(int i=1;i<=16;i++){Z v;require(!__builtin_mul_overflow(D[i],lcm16/i,&v));add(W,v);}
 require(W>0&&N>0);
 require(pairs%lcm16==0&&positive%lcm16==0&&negative%lcm16==0);
 cout<<"L "<<L<<" diameter "<<diameter<<" words "<<n<<" skipped "<<skipped
     <<" N "<<str(N)<<" D720720 "<<str(W)
     <<" pairs "<<str(pairs/lcm16)<<" positive "<<str(positive/lcm16)
     <<" negative "<<str(negative/lcm16)<<endl;
}


int main(int argc,char**argv){
 require(argc>=2);init();ios::sync_with_stdio(false);cin.tie(nullptr);
 map<Word,int> terms;string line;
 while(getline(cin,line)){
   istringstream f(line);int c;require(bool(f>>c)&&c&&abs(c)<=150000000);
   Word w={};int x,y,j,r=0;
   while(f>>x){require(bool(f>>y>>j)&&r<8);w[r++]=label({x,y},j);}
   require(f.eof()&&r>0);require(terms.emplace(w,c).second);
 }
 for(int i=1;i<argc;i++){
  int L=stoi(argv[i]);require(L>=9&&L<=300&&L%3==0);
  quotient(terms,L);
 }
}
