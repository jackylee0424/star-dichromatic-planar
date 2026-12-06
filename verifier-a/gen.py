"""Test-input generators (tests and benchmarks only; not used by verify.py).

Planarity is by construction: a random triangulation of the sphere (vertex
insertion into random faces, then random edge flips), optionally thinned,
then every edge gets one random orientation (so the digraph is simple).
"""

import json
import random
from fractions import Fraction


def random_triangulation(n, rng, flips=None):
    """Edge set of a random maximal planar graph on n >= 3 vertices."""
    tris = [(0, 1, 2), (0, 2, 1)]  # the two faces of a triangle
    for v in range(3, n):
        i = rng.randrange(len(tris))
        a, b, c = tris.pop(i)
        tris += [(a, b, v), (b, c, v), (c, a, v)]
    edges = set()
    for t in tris:
        for i in range(3):
            x, y = t[i], t[(i + 1) % 3]
            edges.add((min(x, y), max(x, y)))
    if flips is None:
        flips = 4 * n
    tri_sets = [frozenset(t) for t in tris]
    for _ in range(flips):
        e = rng.choice(sorted(edges))
        a, b = e
        adjt = [t for t in tri_sets if a in t and b in t]
        if len(adjt) != 2:
            continue
        c = next(iter(adjt[0] - {a, b}))
        d = next(iter(adjt[1] - {a, b}))
        if c == d or (min(c, d), max(c, d)) in edges:
            continue
        edges.remove(e)
        edges.add((min(c, d), max(c, d)))
        tri_sets.remove(adjt[0])
        tri_sets.remove(adjt[1])
        tri_sets += [frozenset((a, c, d)), frozenset((b, c, d))]
    return sorted(edges)


def random_planar_digraph(n, rng, keep=1.0, flips=None):
    if n < 3:
        edges = [(0, 1)] if n == 2 and rng.random() < keep else []
    else:
        edges = [e for e in random_triangulation(n, rng, flips) if rng.random() < keep]
    arcs = []
    for u, v in edges:
        arcs.append([u, v] if rng.random() < 0.5 else [v, u])
    rng.shuffle(arcs)
    return arcs


def random_weights(n, rng, kind):
    if kind == "uniform":
        return ["1"] * n
    if kind == "int":
        w = [str(rng.randint(0, 5)) for _ in range(n)]
        if all(x == "0" for x in w):
            w[0] = "1"
        return w
    if kind == "rational":
        out = []
        for _ in range(n):
            f = Fraction(rng.randint(0, 9), rng.randint(1, 4))
            out.append(str(f.numerator) if f.denominator == 1 else "%d/%d" % (f.numerator, f.denominator))
        if all(x == "0" for x in out):
            out[0] = "1"
        return out
    raise ValueError(kind)


def hs_witness(n, arcs, weights, g, note=None):
    d = {"claim": "hs-violation", "n": n, "arcs": arcs, "g": g, "weights": weights}
    if note:
        d["note"] = note
    return d


def gw_witness(n, arcs, weights, lp, note=None):
    d = {"claim": "gw-dfvs-violation", "n": n, "arcs": arcs, "weights": weights,
         "lp_point": lp}
    if note:
        d["note"] = note
    return d


def dumps(d):
    return json.dumps(d).encode("utf-8")


def grid_face_cyclic(r, c):
    """r x c grid; every bounded (square) face is a directed 4-cycle."""
    idx = lambda i, j: i * c + j
    arcs = []
    for i in range(r):
        for j in range(c):
            if j + 1 < c:
                a, b = idx(i, j), idx(i, j + 1)
                arcs.append([a, b] if (i + j) % 2 == 0 else [b, a])
            if i + 1 < r:
                a, b = idx(i, j), idx(i + 1, j)
                arcs.append([a, b] if (i + j) % 2 == 1 else [b, a])
    return r * c, arcs


def tri_lattice_face_cyclic(r, c):
    """r x c triangular lattice; every bounded (triangular) face is a
    directed 3-cycle: horizontals right, verticals down, diagonals up-left."""
    idx = lambda i, j: i * c + j
    arcs = []
    for i in range(r):
        for j in range(c):
            if j + 1 < c:
                arcs.append([idx(i, j), idx(i, j + 1)])
            if i + 1 < r:
                arcs.append([idx(i, j), idx(i + 1, j)])
            if i + 1 < r and j + 1 < c:
                arcs.append([idx(i + 1, j + 1), idx(i, j)])
    return r * c, arcs


def random_digirth4(n, rng, keep=1.0, flips=None):
    """Random planar digraph with no directed triangle: random orientation of
    a random triangulation, then one arc of each directed triangle removed."""
    arcs = random_planar_digraph(n, rng, keep=keep, flips=flips)
    aset = set(map(tuple, arcs))
    out = {}
    for u, v in aset:
        out.setdefault(u, set()).add(v)
    changed = True
    while changed:
        changed = False
        for u, v in sorted(aset):
            for w in sorted(out.get(v, ())):
                if u in out.get(w, ()):
                    e = rng.choice([(u, v), (v, w), (w, u)])
                    aset.discard(e)
                    out[e[0]].discard(e[1])
                    changed = True
                    break
            if changed:
                break
    return [list(a) for a in sorted(aset)]


def tri_cylinder_face_cyclic(r, c):
    """Triangular lattice wrapped in the column direction (an annulus, so
    planar); every triangular face is a directed 3-cycle.  Needs c >= 4."""
    idx = lambda i, j: i * c + (j % c)
    arcs = []
    for i in range(r):
        for j in range(c):
            arcs.append([idx(i, j), idx(i, j + 1)])
            if i + 1 < r:
                arcs.append([idx(i, j), idx(i + 1, j)])
                arcs.append([idx(i + 1, j + 1), idx(i, j)])
    return r * c, arcs
