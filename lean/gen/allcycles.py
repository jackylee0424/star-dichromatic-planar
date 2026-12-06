"""Enumerate directed simple cycles (each once, rooted at its smallest vertex), up to length L.
Usage: python -I allcycles.py graph.json L out.json"""
import json, sys
from collections import Counter
sys.setrecursionlimit(10000)
d = json.load(open(sys.argv[1], encoding="utf-8")); L = int(sys.argv[2])
n = d["n"]; out = [[] for _ in range(n)]
for u, v in d["arcs"]: out[u].append(v)
res = []
def dfs(s, path, onp):
    u = path[-1]
    for w in out[u]:
        if w == s: res.append(list(path))
        elif w > s and w not in onp and len(path) < L:
            path.append(w); onp.add(w); dfs(s, path, onp); path.pop(); onp.discard(w)
for s in range(n): dfs(s, [s], {s})
print(len(res), sorted(Counter(map(len, res)).items()))
json.dump(res, open(sys.argv[3], "w"))
