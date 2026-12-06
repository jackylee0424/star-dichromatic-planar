"""Grow a directed-cycle certificate for the branch and bound: start from all directed cycles of
length <= L0, run the C++ mirror `bbc` (mode 'all'), add a shortest directed cycle of D[tot] for
every failing leaf, repeat until the search succeeds.
Usage: python -I grow.py graph.json D L0 bbc_binary workdir out_cycles.json"""
import json, os, subprocess, sys
from collections import deque
gpath, D, L0, BBC, W, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6]
d = json.load(open(gpath, encoding="utf-8")); n = d["n"]; A = [tuple(a) for a in d["arcs"]]
out = [[] for _ in range(n)]
for u, v in A: out[u].append(v)
os.makedirs(W, exist_ok=True)
open(f"{W}/arcs.txt", "w").write("".join(f"{u} {v}\n" for u, v in A))
cl = []
def dfs(s, path, onp):
    u = path[-1]
    for w in out[u]:
        if w == s: cl.append(list(path))
        elif w > s and w not in onp and len(path) < L0:
            path.append(w); onp.add(w); dfs(s, path, onp); path.pop(); onp.discard(w)
for s in range(n): dfs(s, [s], {s})
cl.sort(key=len)
def shortest_cycle(S):
    best = None
    for s in sorted(S):
        par = {s: None}; q = deque([s]); found = None
        while q and found is None:
            x = q.popleft()
            for y in out[x]:
                if y not in S: continue
                if y == s: found = x; break
                if y not in par: par[y] = x; q.append(y)
        if found is not None:
            c = [found]
            while par[c[-1]] is not None: c.append(par[c[-1]])
            c = c[::-1]
            if best is None or len(c) < len(best): best = c
    return best
for it in range(200):
    open(f"{W}/cyc.txt", "w").write("".join(" ".join(map(str, c)) + "\n" for c in cl))
    r = subprocess.run([BBC, str(n), str(D), f"{W}/arcs.txt", f"{W}/cyc.txt", "all"], capture_output=True, text=True).stdout.split("\n")
    print(it, len(cl), r[0], flush=True)
    fails = [int(x.split()[1]) for x in r[1:] if x.startswith("F")]
    if not fails: break
    have = {frozenset(c) for c in cl}; add = 0
    for m in fails:
        S = {i for i in range(n) if m >> i & 1}
        c = shortest_cycle(S)
        assert c is not None, "acyclic failing leaf: the bound is false"
        if frozenset(c) not in have: have.add(frozenset(c)); cl.append(c); add += 1
    if add == 0: sys.exit("no progress")
json.dump(cl, open(OUT, "w"))
