"""Differential test: verify.py (both algorithms forced) against the brute
force over all 2^n subsets (controls/bruteforce.py), on random planar
digraphs with n <= NMAX, plus some known non-planar ones.

    python bench/stress_bruteforce.py COUNT NMAX SEED

Planarity is known by construction (random triangulation subgraphs are
planar; adding a disjoint oriented K3,3 or K5 makes the graph non-planar).
Every field the brute force computes must match exactly.
"""

import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "controls"))
import bruteforce as B  # noqa: E402
import gen as G  # noqa: E402
import verify as V  # noqa: E402


def random_case(rng, nmax):
    n = rng.randint(1, nmax)
    fam = rng.random()
    planar = True
    if fam < 0.45:
        arcs = G.random_planar_digraph(n, rng, keep=rng.choice([0.6, 0.8, 1.0]),
                                       flips=rng.choice([0, 2 * n, 10 * n]))
    elif fam < 0.7:
        arcs = G.random_digirth4(n, rng, keep=rng.choice([0.8, 1.0]), flips=5 * n)
    elif fam < 0.85:
        r = rng.randint(2, 4)
        c = max(2, min(nmax // r, rng.randint(2, 6)))
        if rng.random() < 0.5:
            n, arcs = G.grid_face_cyclic(r, c)
        else:
            n, arcs = G.tri_lattice_face_cyclic(r, c)
        arcs = [a for a in arcs if rng.random() < 0.9]
    else:
        # non-planar: random planar part plus a disjoint oriented K3,3 or K5
        k5 = rng.random() < 0.5
        extra = 5 if k5 else 6
        n0 = max(0, min(nmax - extra, n))
        arcs = G.random_planar_digraph(n0, rng) if n0 else []
        if k5:
            pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        else:
            pairs = [(i, 3 + j) for i in range(3) for j in range(3)]
        for i, j in pairs:
            a, b = n0 + i, n0 + j
            arcs.append([a, b] if rng.random() < 0.5 else [b, a])
        n = n0 + extra
        planar = False
    # relabel randomly
    perm = list(range(n))
    rng.shuffle(perm)
    arcs = [[perm[u], perm[v]] for u, v in arcs]
    rng.shuffle(arcs)
    if rng.random() < 0.5:
        w = G.random_weights(n, rng, rng.choice(["uniform", "int", "rational"]))
        wit = G.hs_witness(n, arcs, w, rng.choice([3, 3, 4, 5, 6]))
    else:
        w = G.random_weights(n, rng, rng.choice(["uniform", "int"]))
        mode = rng.random()
        if mode < 0.4:
            # indicator of a random feedback set (greedy), so x is feasible
            x = [Fraction(rng.choice([0, 0, 1, 2]), rng.choice([1, 2, 3])) for _ in range(n)]
        elif mode < 0.8:
            d = rng.choice([2, 3, 4])
            x = [Fraction(1, d)] * n
        else:
            x = [Fraction(rng.randint(-1, 3), rng.randint(1, 3)) for _ in range(n)]
        wit = G.gw_witness(n, arcs, w, [str(t) for t in x])
    return wit, planar


def compare(wit, planar, method="both"):
    v = V.verify_bytes(G.dumps(wit), method=method)
    b = B.as_strings(B.analyse(wit, planar))
    bad = []
    for k, want in b.items():
        if v.get(k) != want:
            bad.append((k, v.get(k), want))
    S = v.get("max_acyclic_set")
    if S is not None:
        if not B.set_is_acyclic(wit["n"], wit["arcs"], S):
            bad.append(("max_acyclic_set", "has a cycle", S))
        if str(sum((Fraction(wit["weights"][i]) for i in S), Fraction(0))) != v["max_acyclic"]:
            bad.append(("max_acyclic_set", "weight", S))
    if v["status"] == "ERROR":
        bad.append(("status", "ERROR", v["reasons"]))
    return v, bad


def main(argv):
    count = int(argv[1]) if len(argv) > 1 else 300
    nmax = int(argv[2]) if len(argv) > 2 else 14
    seed = int(argv[3]) if len(argv) > 3 else 1
    rng = random.Random(seed)
    t0 = time.time()
    tally = {}
    nfail = 0
    for it in range(count):
        wit, planar = random_case(rng, nmax)
        v, bad = compare(wit, planar)
        tally[v["status"]] = tally.get(v["status"], 0) + 1
        if bad:
            nfail += 1
            print("MISMATCH case %d n=%d: %s" % (it, wit["n"], bad[:3]), flush=True)
    print("%d cases, nmax %d, seed %d: %d mismatches; statuses %s; %.1f s"
          % (count, nmax, seed, nfail, sorted(tally.items()), time.time() - t0))
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
