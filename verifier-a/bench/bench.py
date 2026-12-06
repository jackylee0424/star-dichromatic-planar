"""Timings of the full verdict (default method `auto`) for n = 20, 40, 60.

    python bench/bench.py REPS

Families (planar by construction): random triangulation, random
triangulation thinned to 80%, random digirth >= 4, face-cyclic grid,
face-cyclic triangular lattice, face-cyclic triangulated annulus (the
widest).  Weights: uniform, or random integers 0..5.  hs claims use g = 3
(g = 4 for digirth-4 families); gw claims use x = 1/2 (feasible only when
digirth >= 2, i.e. always) to exercise the LP check as well.
"""
import os, sys, time, random, statistics
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import verify as V, gen as G

SHAPES = {20: (4, 5), 40: (5, 8), 60: (6, 10)}


def family(name, n, rng):
    r, c = SHAPES[n]
    if name == "triangulation":
        return n, G.random_planar_digraph(n, rng, flips=10 * n), 3
    if name == "triangulation 80%":
        return n, G.random_planar_digraph(n, rng, keep=0.8, flips=10 * n), 3
    if name == "random digirth>=4":
        return n, G.random_digirth4(n, rng, flips=10 * n), 4
    if name == "grid face-cyclic":
        return G.grid_face_cyclic(r, c) + (4,)
    if name == "tri lattice face-cyclic":
        return G.tri_lattice_face_cyclic(r, c) + (3,)
    if name == "tri annulus face-cyclic":
        return G.tri_cylinder_face_cyclic(r, c) + (3,)


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rng = random.Random(20261205)
    print("| family | n | claim | weights | reps | dp width | median s | max s | dp max s | bb max s | statuses |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for fam in ["triangulation", "triangulation 80%", "random digirth>=4", "grid face-cyclic",
                "tri lattice face-cyclic", "tri annulus face-cyclic"]:
        for n in (20, 40, 60):
            for claim in ("hs", "gw"):
                for kind in ("uniform", "int"):
                    det = "face" in fam
                    k = 1 if (det and kind == "uniform") else reps
                    times, dpt, bbt, widths, st = [], [], [], [], {}
                    for _ in range(k):
                        nn, arcs, g = family(fam, n, rng)
                        w = G.random_weights(nn, rng, kind)
                        if claim == "hs":
                            wit = G.hs_witness(nn, arcs, w, g)
                        else:
                            wit = G.gw_witness(nn, arcs, w, ["1/2"] * nn)
                        t = time.time()
                        v = V.verify_bytes(G.dumps(wit))
                        times.append(time.time() - t)
                        dpt.append(V.LAST_TIMINGS.get("dp", 0.0))
                        bbt.append(V.LAST_TIMINGS.get("bb", 0.0))
                        widths.append(v["certificates"].get("max_acyclic", {}).get("dp_width", -1))
                        st[v["status"]] = st.get(v["status"], 0) + 1
                    print("| %s | %d | %s | %s | %d | %d-%d | %.2f | %.2f | %.2f | %.2f | %s |" % (
                        fam, n, claim, kind, k, min(widths), max(widths),
                        statistics.median(times), max(times), max(dpt), max(bbt),
                        " ".join("%s:%d" % kv for kv in sorted(st.items()))), flush=True)


if __name__ == "__main__":
    main()
