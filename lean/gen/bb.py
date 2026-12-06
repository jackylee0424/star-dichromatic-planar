"""Exact Python mirror of the Lean checker `chkG` (HsLean/Defs.lean), for node counts.
Usage: python -I bb.py graph.json cycles.json D [all]
D = claimed maximum size of an acyclic set. With 'all', keeps going after failures and
writes the failing leaves' sets to fails.json (cwd)."""
import json, sys
sys.setrecursionlimit(100000)
d = json.load(open(sys.argv[1], encoding="utf-8"))
n = d["n"]; A = [tuple(e) for e in d["arcs"]]; D = int(sys.argv[3])
ALL = len(sys.argv) > 4
cl = json.load(open(sys.argv[2]))
adj = [0] * n
for u, v in A: adj[u] |= 1 << v; adj[v] |= 1 << u
masks = [sum(1 << v for v in c) for c in cl]
def popc(m): return bin(m).count("1")
def single(r): return r & (r - 1) == 0
def pair(r): return single(r & (r - 1))
st = {"nodes": 0, "work": 0, "fail": []}
def chk(fuel, cs, inM, und):
    st["nodes"] += 1
    if fuel == 0: return False
    tot = inM | und
    ins = [c for c in cs if c & tot == c]
    st["work"] += len(cs) + 4 * len(ins)
    if any(c & inM == c for c in ins): return True
    s1 = [c for c in ins if single(c & und)]; s2 = [c for c in ins if pair(c & und)]
    k = 0; used = 0
    for c in s1 + s2 + ins:
        if c & und & used == 0: used |= c & und; k += 1
    if popc(tot) <= D + k: return True
    pk = s1[0] if s1 else s2[0] if s2 else ins[0] if ins else None
    if pk is None: st["fail"].append(tot); return False
    r = pk & und
    best = 0; v = 0
    for i in range(n):
        if (r >> i) & 1 and best <= popc(adj[i] & tot):
            best = popc(adj[i] & tot) + 1; v = i
    b = 1 << v
    a = chk(fuel - 1, ins, inM | b, und ^ b)
    if not a and not ALL: return False
    c2 = chk(fuel - 1, ins, inM, und ^ b)
    return a and c2
ok = chk(n + 1, masks, 0, (1 << n) - 1)
print("ok", ok, "nodes", st["nodes"], "work", st["work"], "fails", len(st["fail"]))
if ALL: json.dump([hex(t) for t in st["fail"]], open("fails.json", "w"))
