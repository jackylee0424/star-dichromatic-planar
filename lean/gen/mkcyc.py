"""Write arcs.txt and cyc.txt (all directed cycles of length <= L) into workdir. Usage: mkcyc.py graph.json L workdir"""
import json, sys, os
d = json.load(open(sys.argv[1], encoding="utf-8")); L = int(sys.argv[2]); W = sys.argv[3]
n = d["n"]; out = [[] for _ in range(n)]
for u, v in d["arcs"]: out[u].append(v)
res = []
def dfs(s, path, onp):
    for w in out[path[-1]]:
        if w == s: res.append(list(path))
        elif w > s and w not in onp and len(path) < L:
            path.append(w); onp.add(w); dfs(s, path, onp); path.pop(); onp.discard(w)
for s in range(n): dfs(s, [s], {s})
res.sort(key=len)
os.makedirs(W, exist_ok=True)
open(f"{W}/arcs.txt", "w").write("".join(f"{u} {v}\n" for u, v in d["arcs"]))
open(f"{W}/cyc{L}.txt", "w").write("".join(" ".join(map(str, c)) + "\n" for c in res))
print(len(res))
