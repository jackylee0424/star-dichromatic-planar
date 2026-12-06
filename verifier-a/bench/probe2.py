"""Ad-hoc probe on structured families: python bench/probe2.py FAMILY ARG KIND ALG"""
import os, sys, time, random
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(here))
import verify as V, gen as G
fam, arg, kind, alg = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
rng = random.Random(5)
if fam == "grid":
    r, c = map(int, arg.split("x")); n, arcs = G.grid_face_cyclic(r, c)
elif fam == "tri":
    r, c = map(int, arg.split("x")); n, arcs = G.tri_lattice_face_cyclic(r, c)
elif fam == "cyl":
    r, c = map(int, arg.split("x")); n, arcs = G.tri_cylinder_face_cyclic(r, c)
elif fam == "dg4":
    n = int(arg); arcs = G.random_digirth4(n, rng, flips=50 * n)
w = G.random_weights(n, rng, kind)
ok, why, out, und = V.check_simple(n, [tuple(a) for a in arcs])
L, W = V.scale_weights([V.parse_rational(s) for s in w])
print(fam, arg, kind, "n", n, "m", len(arcs), "widths", V.dp_widths(n, out), flush=True)
t = time.time()
if alg in ("bb", "both"):
    b = V.max_acyclic_bb(n, out, W)
    print("  bb", b[0], b[2], round(time.time() - t, 2), flush=True)
t = time.time()
if alg in ("dp", "both"):
    d = V.max_acyclic_dp(n, out, W)
    print("  dp", d[0], d[2], round(time.time() - t, 2), flush=True)
