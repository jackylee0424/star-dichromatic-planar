// Experimental B&B (not a Lean mirror): acyclic-set bound with r-fold greedy packing bounds.
// Usage: bbx n D arcs cycles R branch(0=maxdeg,1=maxcyc) nodelimit
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n, D, R, BR; long long LIM; vector<u64> adj; long long nodes = 0, fails = 0;
static inline int pc(u64 x){return __builtin_popcountll(x);}
static inline bool single(u64 r){return (r & (r-1)) == 0;}
static inline bool pairb(u64 r){return single(r & (r-1));}
bool chk(const vector<u64>& cs, u64 inM, u64 und){
  nodes++; if(nodes > LIM) return false;
  u64 tot = inM|und; vector<u64> ins;
  for(u64 c: cs) if((c&tot)==c) ins.push_back(c);
  for(u64 c: ins) if((c&inM)==c) return true;
  vector<u64> ord; for(u64 c: ins) if(single(c&und)) ord.push_back(c);
  for(u64 c: ins) if(!single(c&und) && pairb(c&und)) ord.push_back(c);
  vector<u64> rest; for(u64 c: ins) if(!pairb(c&und)) rest.push_back(c);
  sort(rest.begin(), rest.end(), [&](u64 a, u64 b){return pc(a&und) < pc(b&und);});
  for(u64 c: rest) ord.push_back(c);
  int best = 0;
  for(int r=1;r<=R;r++){
    int load[64]={0}; int m=0;
    for(u64 c: ord){ u64 x=c&und; bool ok=true; for(u64 y=x;y;y&=y-1) if(load[__builtin_ctzll(y)]>=r){ok=false;break;}
      if(ok){ m++; for(u64 y=x;y;y&=y-1) load[__builtin_ctzll(y)]++; } }
    best = max(best, (m + r - 1)/r);
  }
  if(pc(tot) <= D + best) return true;
  if(ord.empty()){ fails++; return false; }
  int v=-1;
  if(BR==0 || !single(ord[0]&und)){
    if(BR==0){ u64 r = ord[0]&und; int b=-1; for(int i=0;i<n;i++) if((r>>i)&1){int dg=pc(adj[i]&tot); if(dg>b){b=dg;v=i;}} }
    else { int cnt[64]={0}; for(u64 c: ins) for(u64 y=c&und;y;y&=y-1) cnt[__builtin_ctzll(y)]++; int b=-1; for(int i=0;i<n;i++) if((und>>i)&1 && cnt[i]>b){b=cnt[i];v=i;} }
  } else v = __builtin_ctzll(ord[0]&und);
  u64 bit=1ULL<<v;
  bool a = chk(ins, inM|bit, und^bit);
  bool a2 = chk(ins, inM, und^bit);
  return a && a2;
}
int main(int argc, char** argv){
  n=atoi(argv[1]); D=atoi(argv[2]); R=atoi(argv[5]); BR=atoi(argv[6]); LIM=atoll(argv[7]); adj.assign(n,0);
  { ifstream f(argv[3]); int u,v; while(f>>u>>v){adj[u]|=1ULL<<v; adj[v]|=1ULL<<u;} }
  vector<u64> cs; { ifstream f(argv[4]); string line; while(getline(f,line)){ istringstream s(line); int x; u64 m=0; bool any=false; while(s>>x){m|=1ULL<<x;any=true;} if(any) cs.push_back(m);} }
  u64 all=(1ULL<<n)-1; bool ok=chk(cs,0,all);
  printf("ok %d nodes %lld fails %lld\n", ok, nodes, fails);
}
