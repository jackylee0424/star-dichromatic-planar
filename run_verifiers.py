#!/usr/bin/env python3
"""Replay the two blind verifiers on the witnesses (Python 3.8+, standard library only).

    python run_verifiers.py            # fast runs (a few seconds) + check every recorded output
    python run_verifiers.py --all      # also re-run the slow ones (about 13 minutes in total)
    python run_verifiers.py --record   # (re)write verifier-*/outputs/<witness>.json for the runs made

verifier-a/ and verifier-b/ were written, blind to each other, to the frozen
specification described in verifier-a/README.md.  They read a witness
{"claim": "hs-violation", "n", "arcs", "g", "weights", "note"} and print one
JSON verdict.  The H1-g*.json witnesses are in that format already.  The
C4coat-g*.json files carry a colouring instead of weights, which the
verifiers do not accept, so this script runs them on a copy in the
verifiers' format (same n, arcs and g, unit weights), written to a temporary
file.

Expected verdicts:

    H1-g6, H1-g7, H1-g8   VIOLATED: planar, simple, digirth g, max_acyclic = n - 12,
                          ratio n/(n-12) > (g-1)/(g-2)
    C4coat-g4..g10        NOT_VIOLATED: planar, simple, digirth g, max_acyclic = n - 4,
                          ratio = (g-1)/(g-2) exactly

For every witness the script checks these values in each available output,
re-checks the maximum acyclic set the verifier returns (a topological sort
here), and checks that verifier A and verifier B agree on every common exact
field.  Outputs of runs it makes are compared with the recorded ones.

Slow runs (one core, timed on the machine that recorded them): verifier B
takes about 1.7 minutes (104 s) on each H1 witness, verifier A about 8 minutes
on H1-g6.  Verifier A did not finish on H1-g7 (n = 68) or H1-g8 (n = 80): it
was stopped unfinished in two separate attempts, after more than 40 and 57
minutes, so there is no verifier A output for those two.  Exit status 0 iff every check passes.
"""
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
WIT = os.path.join(HERE, "witnesses")
VERIFIERS = ("verifier-a", "verifier-b")
NAMES = ["H1-g6", "H1-g7", "H1-g8"] + [f"C4coat-g{g}" for g in range(4, 11)]
SLOW = {("verifier-a", "H1-g6"), ("verifier-b", "H1-g6"), ("verifier-b", "H1-g7"), ("verifier-b", "H1-g8")}
UNFINISHED = {("verifier-a", "H1-g7"), ("verifier-a", "H1-g8")}
COMMON = ["status", "n", "m", "simple", "planar", "digirth", "total", "max_acyclic", "ratio", "threshold"]
MAX_SET = {"verifier-a": "max_acyclic_set", "verifier-b": "max_set"}


def acyclic(keep, arcs):
    keep = set(keep)
    indeg = {v: 0 for v in keep}
    out = {v: [] for v in keep}
    for u, v in arcs:
        if u in keep and v in keep:
            out[u].append(v)
            indeg[v] += 1
    stack = [v for v in keep if indeg[v] == 0]
    seen = 0
    while stack:
        u = stack.pop()
        seen += 1
        for w in out[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    return seen == len(keep)


def verifier_input(name, tmp):
    """Path of a file in the verifiers' format for this witness."""
    path = os.path.join(WIT, name + ".json")
    with open(path, encoding="utf-8") as f:
        d = json.load(f)
    if "colouring" not in d:
        return path, d
    copy = {"claim": "hs-violation", "n": d["n"], "arcs": d["arcs"], "g": d["g"], "weights": ["1"] * d["n"],
            "note": f"witnesses/{name}.json in the verifiers' format: same n, arcs and g, unit weights"}
    out = os.path.join(tmp, name + ".verifier-input.json")
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(copy))
    return out, d


def expected(d):
    n, g = d["n"], d["g"]
    alpha = n - 4 if "colouring" in d else n - 12
    ratio, thr = Fraction(n, alpha), Fraction(g - 1, g - 2)
    return {"status": "NOT_VIOLATED" if "colouring" in d else "VIOLATED", "n": n, "m": len(d["arcs"]),
            "simple": True, "planar": True, "digirth": g, "total": str(n), "max_acyclic": str(alpha),
            "ratio": str(ratio), "threshold": str(thr)}


def main(argv):
    run_all, record = "--all" in argv, "--record" in argv
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        for name in NAMES:
            path, d = verifier_input(name, tmp)
            exp = expected(d)
            arcs = [tuple(a) for a in d["arcs"]]
            print(f"== {name}  (n = {d['n']}, g = {d['g']}; expected {exp['status']},"
                  f" max_acyclic {exp['max_acyclic']}, ratio {exp['ratio']} vs {exp['threshold']})")
            outs = {}
            for ver in VERIFIERS:
                rec_path = os.path.join(HERE, ver, "outputs", name + ".json")
                recorded = None
                if os.path.exists(rec_path):
                    with open(rec_path, encoding="utf-8") as f:
                        recorded = json.load(f)
                if (ver, name) in UNFINISHED:
                    print(f"   {ver}: no output (did not finish within 40 minutes; see the docstring)")
                    continue
                note = ""
                if run_all or (ver, name) not in SLOW:
                    script = os.path.join(HERE, ver, "verify.py")
                    t0 = time.time()
                    proc = subprocess.run([sys.executable, script, path], capture_output=True, text=True)
                    took = f"re-run in {time.time() - t0:.1f} s"
                    try:
                        out = json.loads(proc.stdout)
                    except ValueError:
                        print(f"   {ver}: no JSON verdict (exit {proc.returncode})\n{proc.stdout}{proc.stderr}")
                        ok = False
                        continue
                    if record:
                        os.makedirs(os.path.dirname(rec_path), exist_ok=True)
                        with open(rec_path, "w", encoding="utf-8", newline="\n") as f:
                            f.write(proc.stdout.strip() + "\n")
                        note = took + "; recorded"
                    elif recorded is None:
                        note = took + "; NO RECORDED OUTPUT"
                        ok = False
                    else:
                        same = recorded == out
                        note = took + ("; identical to the recorded output" if same else
                                       "; DIFFERS from the recorded output")
                        ok = ok and same
                else:
                    if recorded is None:
                        print(f"   {ver}: no recorded output")
                        ok = False
                        continue
                    out = recorded
                    note = "recorded output (slow; re-run with --all)"
                bad = [k for k in COMMON if out.get(k) != exp[k]]
                ms = out.get(MAX_SET[ver]) or []
                if not (len(set(ms)) == int(exp["max_acyclic"]) and acyclic(ms, arcs)):
                    bad.append("its maximum acyclic set")
                print(f"   {ver}: {out.get('status')}, planar {str(out.get('planar')).lower()},"
                      f" digirth {out.get('digirth')}, max_acyclic {out.get('max_acyclic')},"
                      f" ratio {out.get('ratio')}, threshold {out.get('threshold')}  [{note}]")
                if bad:
                    print(f"      FAILED: {', '.join(bad)}")
                    ok = False
                outs[ver] = out
            if len(outs) == 2:
                diff = [k for k in COMMON if outs["verifier-a"].get(k) != outs["verifier-b"].get(k)]
                print("   A and B agree on " + ", ".join(COMMON) if not diff else
                      f"   A and B DISAGREE on {', '.join(diff)}")
                ok = ok and not diff
            print()
    print("ALL OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
