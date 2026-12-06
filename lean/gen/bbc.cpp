// Fast mirror of the Lean checker `chkG` (HsLean/Defs.lean) for n <= 64, for node counts and
// for growing the cycle certificate. Same decisions as the Lean function (exact mirror):
// filter cycles inside tot, close if a cycle inside inM, packing bound over s1 ++ s2 ++ ins,
// pick cycle (s1, s2, first), pick max-degree vertex (ties: last one with b <= deg, as Lean).
// Usage: bbc n D arcsfile cyclesfile [all]   (arcs: "u v" lines; cycles: one per line, vertices)
// Output: ok, nodes; with 'all' prints failing leaves' tot masks as "F <mask>".
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n, D; bool ALL; vector<u64> adj; long long nodes = 0; vector<u64> fails;
static inline int pc(u64 x){return __builtin_popcountll(x);}
static inline bool single(u64 r){return (r & (r-1)) == 0;}
static inline bool pairb(u64 r){return single(r & (r-1));}
bool chk(int fuel, const vector<u64>& cs, u64 inM, u64 und){
  nodes++;
  if(fuel==0) return false;
  u64 tot = inM|und; vector<u64> ins; ins.reserve(cs.size());
  for(u64 c: cs) if((c&tot)==c) ins.push_back(c);
  for(u64 c: ins) if((c&inM)==c) return true;
  vector<u64> s1, s2; for(u64 c: ins){ if(single(c&und)) s1.push_back(c); } for(u64 c: ins){ if(pairb(c&und)) s2.push_back(c);}
  int k=0; u64 used=0;
  auto pk=[&](const vector<u64>& L){ for(u64 c: L) if(((c&und)&used)==0){used|=c&und;k++;} };
  pk(s1); pk(s2); pk(ins);
  if(pc(tot) <= D + k) return true;
  u64 c; if(!s1.empty()) c=s1[0]; else if(!s2.empty()) c=s2[0]; else if(!ins.empty()) c=ins[0]; else { fails.push_back(tot); return false; }
  u64 r = c & und; int b=0, v=0;
  for(int i=0;i<n;i++) if((r>>i)&1){ int dg=pc(adj[i]&tot); if(b<=dg){ b=dg+1; v=i; } }
  u64 bit = 1ULL<<v;
  bool a = chk(fuel-1, ins, inM|bit, und^bit);
  if(!a && !ALL) return false;
  bool a2 = chk(fuel-1, ins, inM, und^bit);
  return a && a2;
}
int main(int argc, char** argv){
  n = atoi(argv[1]); D = atoi(argv[2]); ALL = argc > 5; adj.assign(n, 0);
  { ifstream f(argv[3]); int u, v; while(f>>u>>v){ adj[u]|=1ULL<<v; adj[v]|=1ULL<<u; } }
  vector<u64> cs; { ifstream f(argv[4]); string line; while(getline(f,line)){ istringstream s(line); int x; u64 m=0; bool any=false; while(s>>x){m|=1ULL<<x; any=true;} if(any) cs.push_back(m);} }
  u64 all = (n==64)? ~0ULL : ((1ULL<<n)-1);
  bool ok = chk(n+1, cs, 0, all);
  printf("ok %d nodes %lld fails %zu\n", ok, nodes, fails.size());
  if(ALL) for(u64 t: fails) printf("F %llu\n", t);
}
