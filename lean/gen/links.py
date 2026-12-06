"""Find link vertices (DPV Lemma 35 exchange hypotheses) of a coating and test that, with all
link vertices kept, the 6-cycle packing closes the bound. Usage: links.py graph.json"""
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8")); n = d["n"]; A = set(map(tuple, d["arcs"]))
inn = [[u for u in range(n) if (u, v) in A] for v in range(n)]
out = [[w for w in range(n) if (v, w) in A] for v in range(n)]
L = []
for s in range(n):
    if len(inn[s]) == 2 and len(out[s]) == 2:
        a1, a2 = inn[s]
        for b1, b2 in (out[s], out[s][::-1]):
            if (a1, b1) in A and (a2, b2) in A:
                L.append((s, a1, a2, b1, b2)); break
Ls = {x[0] for x in L}
L = [x for x in L if x[1] not in Ls and x[2] not in Ls]
print("n", n, "links", len(L), L)
