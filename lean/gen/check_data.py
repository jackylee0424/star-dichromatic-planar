"""Cross-check each HsLean/<Name>Data.lean against its witness JSON (independent of gen_data.py):
the sha256 in the header matches the file, the Lean arc list equals the JSON arcs in order, n
matches, and (equality graphs) the Lean colouring equals the JSON colouring.
Usage (from lean/): python -I gen/check_data.py"""
import hashlib, json, re, sys
G = [("H1", "../witnesses/H1-g6.json"), ("H1g7", "../witnesses/H1-g7.json"),
     ("H1g8", "../witnesses/H1-g8.json")] + \
    [(f"E{g}", f"../witnesses/C4coat-g{g}.json") for g in range(4, 11)]
bad = 0
for name, jp in G:
    raw = open(jp, "rb").read(); d = json.loads(raw.decode("utf-8")); sha = hashlib.sha256(raw).hexdigest()
    lean = open(f"HsLean/{name}Data.lean", encoding="utf-8").read()
    ok = sha in lean and jp.removeprefix("../") in lean
    m = re.search(r"def arcs : List \(Nat × Nat\) :=\s*\[(.*?)\]\n", lean, re.S)
    n = int(re.search(r"on the vertices `0, …, (\d+)`", lean).group(1)) + 1; arcs = [[int(a), int(b)] for a, b in re.findall(r"\((\d+), (\d+)\)", m.group(1))]
    ok &= n == d["n"] and arcs == d["arcs"]
    if "colouring" in d:
        m2 = re.search(r"def colours : List \(Fin (\d+)\) :=\s*\[(.*?)\]\n", lean, re.S)
        cols = [int(x) for x in re.findall(r"\d+", m2.group(2))]
        ok &= cols == d["colouring"] and int(m2.group(1)) == d["g"] - 1
    print(name, "OK" if ok else "MISMATCH", "n", n, "arcs", len(arcs), sha[:16])
    bad += not ok
sys.exit(bad)
