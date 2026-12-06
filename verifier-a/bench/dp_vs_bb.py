"""DP against branch and bound (both run to completion) on random planar
digraphs with 20 <= n <= 60:  python bench/dp_vs_bb.py COUNT SEED"""
import os, sys, time, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import verify as V, gen as G

count = int(sys.argv[1]) if len(sys.argv) > 1 else 100
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
rng = random.Random(seed)
t0 = time.time()
bad = 0
for it in range(count):
    n = rng.randint(20, 60)
    f = rng.random()
    if f < 0.4:
        arcs = G.random_planar_digraph(n, rng, keep=rng.choice([0.7, 0.85, 1.0]), flips=10 * n)
    elif f < 0.6:
        arcs = G.random_digirth4(n, rng, flips=10 * n)
    else:
        r = rng.randint(3, 6)
        c = max(4, n // r)
        maker = rng.choice([G.grid_face_cyclic, G.tri_lattice_face_cyclic, G.tri_cylinder_face_cyclic])
        if maker is G.tri_cylinder_face_cyclic:
            r = min(r, 5)
        n, arcs = maker(r, c)
        arcs = [a for a in arcs if rng.random() < 0.95]
    ok, why, out, und = V.check_simple(n, [tuple(a) for a in arcs])
    assert ok
    kind = rng.choice(["uniform", "int", "rational"])
    L, W = V.scale_weights([V.parse_rational(s) for s in G.random_weights(n, rng, kind)])
    try:
        b, S, st = V.compute_max_acyclic(n, out, W, "both")
    except V.VerifierError as e:
        bad += 1
        print("DISAGREE/ERROR case", it, n, e, flush=True)
print("%d cases seed %d: %d failures, %.1f s" % (count, seed, bad, time.time() - t0))
sys.exit(1 if bad else 0)
