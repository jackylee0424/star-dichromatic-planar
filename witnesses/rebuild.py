#!/usr/bin/env python3
"""Rebuild every witness from Dreyer-Pinlou-Valicov's constructions (Python 3.8+, stdlib only).

    python witnesses/rebuild.py

Dreyer, Pinlou, Valicov, "Feedback vertex sets of planar digraphs with fixed
digirth", arXiv:2605.12279 (v2, 13 Jul 2026).  The constructions are theirs.

A g-coating (their Def. 32 and 43) is built from a plane skeleton G, given by a
rotation system, and a coating function h, which gives every corner (v, i) of
G a number h(v, i) >= 1 of coating vertices:

  * every skeleton vertex v becomes a directed cycle C_v which runs, in
    clockwise order around v, through a link vertex s_e for each edge e at v
    and the h(v, i) coating vertices of each corner;
  * the two cycles C_u, C_v of an edge e = uv share the link vertex s_e, and
    two link arcs are added: from the in-neighbour of s_e on C_u to the
    out-neighbour of s_e on C_v, and symmetrically.

This script rebuilds:

  H1-g6.json   H_1 of their Thm 51(i) (Section 3.4.1, Fig. 22), a 6-coating
               of a 12-vertex skeleton G_1;
  H1-g7.json   H_1 shifted by r = 1 (their Thm 48): every corner holding a
  H1-g8.json   vertex of a minimum FVS without link vertices gets r more
               coating vertices; r = 1, 2 give a 7- and an 8-coating;
  C4coat-g*.json  their Application 46: the g-coating of the 4-cycle with
               corner values alternating (1, g-3) and (g-3, 1), g = 4..10.

and checks that the arc lists are identical, in order, to the witness files.

Reading Fig. 22.  The skeletons and corner values were read from the PDF text
layer of Fig. 22 (vertex labels and the blue corner values, with their
coordinates); the numbers are below.  Each corner value is assigned to the
corner (angular sector at the nearest skeleton vertex) that contains it.  The
cycle edges of the figure are drawn as concentric circle arcs, so for those
the direction at a vertex is the tangent of the circle, not the chord.  This
geometric step uses floating point, but only to decide which corner a label
sits in; everything it produces is then checked exactly.

Fidelity check.  DPV's Observation 52(2) tabulates the directed distances
between the four link vertices on the edges u0v0, v0w0, w0x0, x0u0 of the
inner 4-cycle, in both H_0 (20 vertices) and H_1 (56 vertices).  The rebuilt
H_0 and H_1 reproduce that table exactly, and both have digirth 6 (their
Observation 52 and Lemma 50).  For the shift (Thm 48) the minimum FVS of H_1
used is listed below as FVS_H1; this script checks that it has 12 vertices,
contains no link vertex and meets every directed cycle.
"""
import json
import math
import os
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- Fig. 22 data (PDF text layer, y up)

POS1 = {"u1": (400, 668), "v1": (559, 508), "w1": (400, 348), "x1": (237, 508),
        "mt": (400, 604), "mr": (496, 508), "mb": (400, 412), "ml": (304, 508),
        "u0": (400, 540), "v0": (430, 508), "w0": (400, 476), "x0": (366, 508)}
EDGES1 = [("u1", "v1"), ("v1", "w1"), ("w1", "x1"), ("x1", "u1"),
          ("mt", "mr"), ("mr", "mb"), ("mb", "ml"), ("ml", "mt"),
          ("u0", "v0"), ("v0", "w0"), ("w0", "x0"), ("x0", "u0"),
          ("u1", "mt"), ("w1", "mb"), ("ml", "x0"), ("mr", "v0")]
LABELS1 = [((216, 508), 3), ((264, 508), 1), ((292, 508), 1), ((316, 496), 1), ((316, 520), 1),
           ((352, 480), 1), ((352, 528), 1), ((385, 508), 1), ((388, 368), 1), ((412, 368), 1),
           ((388, 400), 1), ((412, 400), 1), ((400, 424), 1), ((400, 456), 1), ((400, 494), 3),
           ((400, 521), 3), ((400, 560), 1), ((400, 592), 1), ((388, 616), 1), ((412, 616), 1),
           ((388, 648), 1), ((412, 648), 1), ((400, 692), 1), ((400, 324), 1), ((416, 508), 1),
           ((444, 492), 1), ((444, 524), 1), ((484, 496), 1), ((484, 520), 1), ((508, 508), 1),
           ((536, 508), 1), ((584, 508), 3)]

POS0 = {"u0": (92, 572), "v0": (154, 508), "w0": (92, 444), "x0": (26, 508)}
EDGES0 = [("u0", "v0"), ("v0", "w0"), ("w0", "x0"), ("x0", "u0")]
LABELS0 = [((92, 592), 1), ((92, 552), 3), ((176, 508), 3), ((137, 508), 1),
           ((9, 508), 3), ((48, 508), 1), ((92, 424), 1), ((92, 464), 3)]

# A minimum FVS of H_1 (vertex ids of H1-g6.json) with no link vertex, used for the
# Thm 48 shift.  It was found by an exact solver with a tie-break against link
# vertices (their Lemma 35 guarantees one exists); it is re-checked below.
FVS_H1 = [16, 21, 23, 27, 28, 32, 37, 41, 45, 48, 50, 52]

# Observation 52(2): d(s_y, s_z), rows z, columns y, for y, z in (uv, vw, wx, xu).
OBS52 = [[0, 2, 5, 2], [4, 0, 4, 5], [5, 2, 0, 2], [4, 5, 4, 0]]


# ---------------------------------------------------------------- coatings

def coat(rot, edges, h):
    """DPV g-coating of a plane skeleton.  rot[v]: edge ids clockwise around v;
    corner i of v lies between rot[v][i] and rot[v][i+1]; h[(v, i)] >= 1."""
    vid, arcs = {}, []

    def new(lbl):
        vid[lbl] = len(vid)
        return vid[lbl]

    for e in range(len(edges)):
        new(("s", e))
    corner = {}
    for v in rot:
        for i in range(len(rot[v])):
            corner[(v, i)] = [new(("c", v, i, j)) for j in range(h[(v, i)])]
    inn, outn = {}, {}
    for v in rot:
        d = len(rot[v])
        seq = []
        for i in range(d):
            seq.append(vid[("s", rot[v][i])])
            seq.extend(corner[(v, i)])
        for j in range(len(seq)):
            arcs.append((seq[j], seq[(j + 1) % len(seq)]))
        for i in range(d):
            e = rot[v][i]
            inn[(v, e)] = corner[(v, (i - 1) % d)][-1]
            outn[(v, e)] = corner[(v, i)][0]
    for e, (u, v) in enumerate(edges):
        arcs.append((inn[(u, e)], outn[(v, e)]))
        arcs.append((inn[(v, e)], outn[(u, e)]))
    return len(vid), arcs, vid


def direction(pos, v, o, curved, centre):
    x0, y0 = pos[v]
    dx, dy = pos[o][0] - x0, pos[o][1] - y0
    if curved:
        rx, ry = x0 - centre[0], y0 - centre[1]
        tx, ty = -ry, rx
        if tx * dx + ty * dy < 0:
            tx, ty = -tx, -ty
        dx, dy = tx, ty
    return math.atan2(dy, dx)


def skeleton_from_figure(pos, edges_named, labels, curved, centre):
    names = sorted(pos)
    idx = {v: i for i, v in enumerate(names)}
    edges = [(idx[a], idx[b]) for a, b in edges_named]
    rot = {}
    for v in names:
        inc = []
        for e, (a, b) in enumerate(edges_named):
            if v in (a, b):
                o = b if a == v else a
                inc.append((-direction(pos, v, o, e in curved, centre), e))   # clockwise
        inc.sort()
        rot[idx[v]] = [e for _, e in inc]
    h = {}
    for (lx, ly), val in labels:
        v = min(names, key=lambda u: (pos[u][0] - lx) ** 2 + (pos[u][1] - ly) ** 2)
        x0, y0 = pos[v]
        la = math.atan2(ly - y0, lx - x0)
        r = rot[idx[v]]
        angs = []
        for e in r:
            a, b = edges_named[e]
            angs.append(direction(pos, v, b if a == v else a, e in curved, centre))
        found = None
        for i in range(len(r)):
            span = (angs[i] - angs[(i + 1) % len(r)]) % (2 * math.pi) or 2 * math.pi
            off = (angs[i] - la) % (2 * math.pi)
            if 0 < off < span:
                found = i
        assert found is not None, (v, lx, ly)
        assert (idx[v], found) not in h, ("two labels in one corner", v, found)
        h[(idx[v], found)] = val
    for v in names:
        for i in range(len(rot[idx[v]])):
            assert (idx[v], i) in h, ("corner without a label", v, i)
    return rot, edges, h, names


def H(k):
    if k == 0:
        return skeleton_from_figure(POS0, EDGES0, LABELS0, set(range(4)), (92, 508))
    return skeleton_from_figure(POS1, EDGES1, LABELS1, set(range(12)), (400, 508))


def c4_coating(g):
    k = 4
    edges = [(i, (i + 1) % k) for i in range(k)]
    rot = {i: [(i - 1) % k, i] for i in range(k)}
    h = {}
    for v in range(k):
        h[(v, 0)], h[(v, 1)] = (1, g - 3) if v % 2 == 0 else (g - 3, 1)
    return coat(rot, edges, h)


# ---------------------------------------------------------------- exact checks

def out_lists(n, arcs):
    out = [[] for _ in range(n)]
    for u, v in arcs:
        out[u].append(v)
    return out


def dist_from(n, out, s):
    d = [None] * n
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in out[u]:
            if d[v] is None:
                d[v] = d[u] + 1
                q.append(v)
    return d


def digirth(n, arcs):
    out = out_lists(n, arcs)
    best = None
    for s in range(n):
        d = dist_from(n, out, s)
        for u, v in arcs:
            if v == s and d[u] is not None and (best is None or d[u] + 1 < best):
                best = d[u] + 1
    return best


def acyclic(n, arcs, keep):
    """Kahn's algorithm on the subdigraph induced by the set keep."""
    indeg = {v: 0 for v in keep}
    out = {v: [] for v in keep}
    for u, v in arcs:
        if u in keep and v in keep:
            out[u].append(v)
            indeg[v] += 1
    q = [v for v in keep if indeg[v] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in out[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == len(keep)


def obs52_table(k):
    rot, edges, h, names = H(k)
    n, arcs, vid = coat(rot, edges, h)
    link = {}
    for e, (a, b) in enumerate(edges):
        nm = {names[a], names[b]}
        for key, pair in (("uv", {"u0", "v0"}), ("vw", {"v0", "w0"}), ("wx", {"w0", "x0"}),
                          ("xu", {"x0", "u0"})):
            if nm == pair:
                link[key] = vid[("s", e)]
    keys = ["uv", "vw", "wx", "xu"]
    out = out_lists(n, arcs)
    dist = {y: dist_from(n, out, link[y]) for y in keys}
    return n, arcs, [[dist[y][link[z]] for y in keys] for z in keys]


def same_arcs(name, arcs):
    with open(os.path.join(HERE, name), encoding="utf-8") as f:
        w = json.load(f)
    return w["arcs"] == [list(a) for a in arcs], w["n"]


def main():
    ok = True

    def report(cond, msg):
        nonlocal ok
        ok = ok and cond
        print(("ok    " if cond else "FAIL  ") + msg)

    for k in (0, 1):
        n, arcs, table = obs52_table(k)
        report(table == OBS52, f"H_{k}: n = {n}, Observation 52(2) distance table {table}"
                               f" {'matches' if table == OBS52 else 'DIFFERS from'} DPV {OBS52}")
        report(digirth(n, arcs) == 6, f"H_{k}: digirth {digirth(n, arcs)} (DPV: 6)")

    rot, edges, h, names = H(1)
    n, arcs, vid = coat(rot, edges, h)
    same, wn = same_arcs("H1-g6.json", arcs)
    report(same and wn == n, f"H1-g6.json: rebuilt H_1 (n = {n}, m = {len(arcs)}) has the same arc list")

    inv = {i: lbl for lbl, i in vid.items()}
    rest = set(range(n)) - set(FVS_H1)
    report(len(FVS_H1) == 12 and all(inv[v][0] == "c" for v in FVS_H1) and acyclic(n, arcs, rest),
           "FVS_H1: 12 coating (non-link) vertices whose removal leaves H_1 acyclic")
    for r in (1, 2):
        h2 = dict(h)
        for v in FVS_H1:
            h2[(inv[v][1], inv[v][2])] += r
        n2, arcs2, _ = coat(rot, edges, h2)
        name = f"H1-g{6 + r}.json"
        same, wn = same_arcs(name, arcs2)
        report(same and wn == n2, f"{name}: Thm 48 shift of H_1 by r = {r} (n = {n2}, m = {len(arcs2)})"
                                  f" has the same arc list")

    for g in range(4, 11):
        n, arcs, _ = c4_coating(g)
        name = f"C4coat-g{g}.json"
        same, wn = same_arcs(name, arcs)
        report(same and wn == n, f"{name}: g-coating of C_4 (Application 46; n = {n}, m = {len(arcs)})"
                                 f" has the same arc list")

    print("ALL OK: every witness is the rebuilt DPV construction" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
