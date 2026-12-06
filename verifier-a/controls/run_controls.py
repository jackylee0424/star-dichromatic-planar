"""Run verify.py on every control in expected.json; exit 0 iff all pass.

Each control is run as a separate process (python verify.py FILE ARGS).
Every expected field must match exactly (rationals as reduced strings).
The returned maximising set is re-checked here by a DFS three-colour cycle
search (independent of verify.py) and its weight is recomputed.
"""

import json
import os
import subprocess
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.join(os.path.dirname(HERE), "verify.py")


def has_cycle(n, arcs, S):
    S = set(S)
    out = {v: [] for v in S}
    for u, v in arcs:
        if u in S and v in S:
            out[u].append(v)
    colour = {v: 0 for v in S}
    for s in S:
        if colour[s]:
            continue
        stack = [(s, iter(out[s]))]
        colour[s] = 1
        while stack:
            v, it = stack[-1]
            for w in it:
                if colour[w] == 1:
                    return True
                if colour[w] == 0:
                    colour[w] = 1
                    stack.append((w, iter(out[w])))
                    break
            else:
                colour[v] = 2
                stack.pop()
    return False


def main():
    with open(os.path.join(HERE, "expected.json")) as fh:
        expected = json.load(fh)
    rows = []
    fails = 0
    for name in sorted(expected):
        e = expected[name]
        path = os.path.join(HERE, e["file"])
        t0 = time.time()
        p = subprocess.run([sys.executable, VERIFY, path] + e["args"],
                           capture_output=True, text=True)
        dt = time.time() - t0
        problems = []
        try:
            v = json.loads(p.stdout)
        except ValueError:
            v = {}
            problems.append("no JSON verdict (rc %d): %s" % (p.returncode, p.stderr[-300:]))
        for k, want in e["expect"].items():
            if k.startswith("_"):
                continue
            if v.get(k, "<missing>") != want:
                problems.append("%s: got %r want %r" % (k, v.get(k, "<missing>"), want))
        S = v.get("max_acyclic_set")
        if S is not None:
            with open(path) as fh:
                w = json.load(fh)
            if has_cycle(w["n"], w["arcs"], S):
                problems.append("max_acyclic_set has a cycle")
            wt = sum((Fraction(w["weights"][i]) for i in S), Fraction(0))
            if str(wt) != v.get("max_acyclic"):
                problems.append("max_acyclic_set weight %s != max_acyclic" % wt)
        ok = not problems
        fails += not ok
        rows.append((name, e["expect"].get("status"), v.get("status"),
                     v.get("ratio", v.get("gap")), "PASS" if ok else "FAIL",
                     "%.2f" % dt, "bf" if e["expect"].get("_bruteforce") else "cf"))
        for pr in problems:
            print("  %s: %s" % (name, pr))
    print("| control | expected | got | ratio/gap | result | s | source |")
    print("|---|---|---|---|---|---|---|")
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")
    print("%d/%d pass" % (len(rows) - fails, len(rows)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
