"""Generate the control witnesses and controls/expected.json.

Expected values come from closed forms (stated next to each control).  For
every control with n <= 20 that parses, the brute force in bruteforce.py
(shares no code with verify.py) is run as well and must agree with the
closed form on every field it computes; otherwise this script stops.

Run from anywhere:  python controls/make_controls.py
"""

import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bruteforce  # noqa: E402

CONTROLS = []


def F(x):
    return str(Fraction(x))


def add(name, witness, expect, planar=True, args=None, raw=None, why=""):
    CONTROLS.append({"name": name, "witness": witness, "raw": raw, "expect": expect,
                     "planar": planar, "args": args or [], "why": why})


def hs(n, arcs, weights, g):
    return {"claim": "hs-violation", "n": n, "arcs": arcs, "g": g, "weights": weights}


def gw(n, arcs, weights, lp):
    return {"claim": "gw-dfvs-violation", "n": n, "arcs": arcs, "weights": weights,
            "lp_point": lp}


def cycle(k):
    return [[i, (i + 1) % k] for i in range(k)]


def tt(k):
    return [[i, j] for i in range(k) for j in range(i + 1, k)]


def k4_triangles():
    """K4 on 0..3 (arcs i -> j for i < j), plus for each arc u -> v a new
    vertex x with v -> x -> u, so each of the 6 triangles u, v, x is a
    directed cycle.  10 vertices, 18 arcs."""
    arcs = []
    tris = []
    x = 4
    for u in range(4):
        for v in range(u + 1, 4):
            arcs += [[u, v], [v, x], [x, u]]
            tris.append([u, v, x])
            x += 1
    return 10, arcs, tris


def k33_cyclic():
    """K3,3 with a_i = i, b_j = 3 + j; a_i -> b_j iff i + j even."""
    arcs = []
    for i in range(3):
        for j in range(3):
            arcs.append([i, 3 + j] if (i + j) % 2 == 0 else [3 + j, i])
    return 6, arcs


def build():
    # --- directed cycles: M = k - 1, ratio k/(k-1), digirth k ---------------
    for k in (3, 4, 5, 6, 8, 12):
        add("c%d_uniform_g%d" % (k, k), hs(k, cycle(k), ["1"] * k, k),
            {"status": "NOT_VIOLATED", "n": k, "m": k, "simple": True, "planar": True,
             "digirth": k, "total": F(k), "max_acyclic": F(k - 1),
             "ratio": F(Fraction(k, k - 1)), "threshold": F(Fraction(k - 1, k - 2))},
            why="C_k: dropping one vertex is necessary and sufficient")
    add("c3_uniform_g3_spec", hs(3, cycle(3), ["1"] * 3, 3),
        {"status": "NOT_VIOLATED", "digirth": 3, "total": "3", "max_acyclic": "2",
         "ratio": "3/2", "threshold": "2"}, why="SPEC control: M = 2, ratio 3/2")
    add("c5_weighted_g5", hs(5, cycle(5), ["1", "2", "3/2", "5", "1/2"], 5),
        {"status": "NOT_VIOLATED", "digirth": 5, "total": "10", "max_acyclic": "19/2",
         "ratio": "20/19", "threshold": "4/3"}, why="drop the lightest vertex (1/2)")
    add("c3_g4_digirth_too_small", hs(3, cycle(3), ["1"] * 3, 4),
        {"status": "INVALID", "digirth": 3, "ratio": "3/2", "threshold": "3/2"},
        why="digirth 3 < g = 4")
    add("c4_g5_digirth_too_small", hs(4, cycle(4), ["1"] * 4, 5),
        {"status": "INVALID", "digirth": 4, "ratio": "4/3", "threshold": "4/3"},
        why="digirth 4 < g = 5")
    add("c3_test_threshold_4_3", hs(3, cycle(3), ["1"] * 3, 3),
        {"status": "VIOLATED", "ratio": "3/2", "threshold": "4/3",
         "TEST_THRESHOLD_NOT_SPEC": True}, args=["--test-threshold", "4/3"],
        why="exercises the VIOLATED branch with a test-only threshold")
    add("c3_c4_disjoint_g3", hs(7, cycle(3) + [[3 + a, 3 + b] for a, b in cycle(4)], ["1"] * 7, 3),
        {"status": "NOT_VIOLATED", "digirth": 3, "total": "7", "max_acyclic": "5",
         "ratio": "7/5", "threshold": "2"}, why="M adds over components: 2 + 3")
    add("single_vertex", hs(1, [], ["1"], 3),
        {"status": "NOT_VIOLATED", "n": 1, "m": 0, "digirth": "inf", "total": "1",
         "max_acyclic": "1", "ratio": "1"}, why="acyclic")

    # --- transitive tournaments: acyclic, M = total, ratio 1 ---------------
    add("tt4_uniform_g5", hs(4, tt(4), ["1"] * 4, 5),
        {"status": "NOT_VIOLATED", "planar": True, "digirth": "inf", "total": "4",
         "max_acyclic": "4", "ratio": "1", "threshold": "4/3"}, why="acyclic")
    add("tt4_weighted_g3", hs(4, tt(4), ["3/7", "0", "2", "5/3"], 3),
        {"status": "NOT_VIOLATED", "digirth": "inf", "total": F(Fraction(3, 7) + 2 + Fraction(5, 3)),
         "max_acyclic": F(Fraction(3, 7) + 2 + Fraction(5, 3)), "ratio": "1"}, why="acyclic")
    add("tt5_nonplanar", hs(5, tt(5), ["1"] * 5, 3),
        {"status": "INVALID", "planar": False, "digirth": "inf", "total": "5",
         "max_acyclic": "5", "ratio": "1"}, planar=False, why="underlying K5")
    add("tt4_gw_zero_lp", gw(4, tt(4), ["1"] * 4, ["0"] * 4),
        {"status": "NOT_VIOLATED", "tau_lower": "0", "lp_value": "0", "lp_feasible": True,
         "gap": None}, why="acyclic: tau = 0 and x = 0 is feasible; gap undefined")

    # --- GW tight family --------------------------------------------------
    n, arcs, tris = k4_triangles()
    x_half = ["1/2"] * 4 + ["0"] * 6
    add("gw_k4_triangles_uniform", gw(n, arcs, ["1"] * n, x_half),
        {"status": "NOT_VIOLATED", "n": 10, "m": 18, "simple": True, "planar": True,
         "digirth": 3, "total": "10", "max_acyclic": "7", "tau_lower": "3",
         "lp_value": "2", "lp_feasible": True, "min_cycle_x": "1", "gap": "3/2",
         "threshold": "3/2"},
        why="tau = 3 (any 2 of the 4 hubs leave a triangle), x = 1/2 on hubs "
            "is feasible (every cycle uses 2 hubs), the 1/3 packing on the 6 "
            "triangles shows tau* = 2: gap exactly 3/2, not > 3/2")
    add("gw_k4_triangles_heavy_x", gw(n, arcs, ["1"] * 4 + ["5"] * 6, x_half),
        {"status": "NOT_VIOLATED", "total": "34", "max_acyclic": "31", "tau_lower": "3",
         "lp_value": "2", "lp_feasible": True, "gap": "3/2"},
        why="same with heavy degree-2 vertices")
    add("gw_k4_triangles_test_threshold", gw(n, arcs, ["1"] * n, x_half),
        {"status": "VIOLATED", "gap": "3/2", "threshold": "4/3",
         "TEST_THRESHOLD_NOT_SPEC": True}, args=["--test-threshold", "4/3"],
        why="exercises the gw VIOLATED branch with a test-only threshold")
    add("gw_k4_triangles_infeasible", gw(n, arcs, ["1"] * n, ["1/4"] + ["1/2"] * 3 + ["0"] * 6),
        {"status": "INVALID", "tau_lower": "3", "lp_value": "7/4", "lp_feasible": False,
         "min_cycle_x": "3/4"},
        why="x lowered on vertex 0: triangle 0, 1, x has x-weight 3/4 < 1")
    add("gw_k4_triangles_negative_x", gw(n, arcs, ["1"] * n, ["-1/2"] + ["3/2"] * 3 + ["0"] * 6),
        {"status": "INVALID", "lp_feasible": False}, why="x < 0")
    add("hs_k4_triangles_uniform_g3", hs(n, arcs, ["1"] * n, 3),
        {"status": "NOT_VIOLATED", "digirth": 3, "total": "10", "max_acyclic": "7",
         "ratio": "10/7"}, why="M = 10 - tau = 7")

    # --- non-planar -------------------------------------------------------
    n6, a6 = k33_cyclic()
    add("k33_cyclic_hs_g4", hs(n6, a6, ["1"] * 6, 4),
        {"status": "INVALID", "planar": False, "simple": True}, planar=False,
        why="K3,3 orientation (SPEC control)")
    add("k33_cyclic_gw", gw(n6, a6, ["1"] * 6, ["1/2"] * 6),
        {"status": "INVALID", "planar": False}, planar=False, why="K3,3")
    sub = []  # K3,3 with every edge subdivided once, arcs oriented around
    nxt = 6
    for u, v in a6:
        sub += [[u, nxt], [nxt, v]]
        nxt += 1
    add("k33_subdivided_hs_g4", hs(nxt, sub, ["1"] * nxt, 4),
        {"status": "INVALID", "planar": False}, planar=False, why="subdivided K3,3")

    # --- not simple -------------------------------------------------------
    add("two_cycle", hs(3, [[0, 1], [1, 0], [1, 2]], ["1"] * 3, 3),
        {"status": "INVALID", "simple": False}, why="u -> v and v -> u (SPEC control)")
    add("two_cycle_gw", gw(2, [[0, 1], [1, 0]], ["1", "1"], ["1", "1"]),
        {"status": "INVALID", "simple": False}, why="2-cycle")
    add("loop", hs(2, [[0, 0], [0, 1]], ["1", "1"], 3),
        {"status": "INVALID", "simple": False}, why="loop")
    add("repeated_arc", hs(3, [[0, 1], [0, 1], [1, 2]], ["1"] * 3, 3),
        {"status": "INVALID", "simple": False}, why="multi-arc")

    # --- structured planar families (brute force) --------------------------
    sys.path.insert(0, os.path.dirname(HERE))
    import gen
    gn, garcs = gen.grid_face_cyclic(4, 4)
    add("grid4x4_face_cyclic_g4", hs(gn, garcs, ["1"] * gn, 4),
        {"status": "NOT_VIOLATED", "digirth": 4, "threshold": "3/2"},
        why="all 9 squares directed; values by brute force")
    tn, tarcs = gen.tri_lattice_face_cyclic(4, 4)
    add("tri4x4_face_cyclic_g3", hs(tn, tarcs, [str(1 + (i % 3)) for i in range(tn)], 3),
        {"status": "NOT_VIOLATED", "digirth": 3}, why="all 18 triangles directed; brute force")
    add("tri4x4_gw_half", gw(tn, tarcs, ["1"] * tn, ["1/2"] * tn),
        {"status": "NOT_VIOLATED", "lp_feasible": True, "min_cycle_x": "3/2"},
        why="x = 1/2 everywhere is feasible (digirth 3); gap by brute force")
    cn, carcs = gen.tri_cylinder_face_cyclic(3, 6)
    add("cyl3x6_face_cyclic_g3", hs(cn, carcs, [str(1 + (i * 7) % 4) for i in range(cn)], 3),
        {"status": "NOT_VIOLATED", "digirth": 3}, why="triangulated annulus; brute force")

    # --- parser and hypothesis rejections ----------------------------------
    base = hs(3, cycle(3), ["1"] * 3, 3)
    bad = [
        ("bad_float_weight", None, '{"claim":"hs-violation","n":3,"arcs":[[0,1],[1,2],[2,0]],"g":3,"weights":[1.0,1,1]}'),
        ("bad_int_weight_json", None, '{"claim":"hs-violation","n":3,"arcs":[[0,1],[1,2],[2,0]],"g":3,"weights":[1,1,1]}'),
        ("bad_decimal_string", dict(base, weights=["0.5", "1", "1"]), None),
        ("bad_negative_weight", dict(base, weights=["-1", "1", "1"]), None),
        ("bad_zero_denominator", dict(base, weights=["1/0", "1", "1"]), None),
        ("bad_all_zero", dict(base, weights=["0", "0", "0"]), None),
        ("bad_weight_count", dict(base, weights=["1", "1"]), None),
        ("bad_arc_range", dict(base, arcs=[[0, 1], [1, 3], [2, 0]]), None),
        ("bad_arc_shape", dict(base, arcs=[[0, 1, 2]]), None),
        ("bad_unknown_key", dict(base, extra=1), None),
        ("bad_hs_with_lp_point", dict(base, lp_point=["1", "1", "1"]), None),
        ("bad_hs_missing_g", {k: v for k, v in base.items() if k != "g"}, None),
        ("bad_g_2", dict(base, g=2), None),
        ("bad_g_string", dict(base, g="4"), None),
        ("bad_claim", dict(base, claim="hs"), None),
        ("bad_n_bool", None, '{"claim":"hs-violation","n":true,"arcs":[],"g":3,"weights":["1"]}'),
        ("bad_n_zero", dict(base, n=0, arcs=[], weights=[]), None),
        ("bad_duplicate_key", None, '{"claim":"hs-violation","n":1,"n":1,"arcs":[],"g":3,"weights":["1"]}'),
        ("bad_not_json", None, "not json"),
        ("bad_gw_fractional_weight", gw(3, cycle(3), ["1/2", "1", "1"], ["1", "0", "0"]), None),
        ("bad_gw_missing_lp", {"claim": "gw-dfvs-violation", "n": 3, "arcs": cycle(3), "weights": ["1"] * 3}, None),
        ("bad_gw_with_g", dict(gw(3, cycle(3), ["1"] * 3, ["1", "0", "0"]), g=3), None),
        ("bad_gw_lp_length", gw(3, cycle(3), ["1"] * 3, ["1", "0"]), None),
        ("bad_gw_lp_float", None, '{"claim":"gw-dfvs-violation","n":3,"arcs":[[0,1],[1,2],[2,0]],"weights":["1","1","1"],"lp_point":[0.5,"1","0"]}'),
    ]
    for name, w, raw in bad:
        add(name, w, {"status": "INVALID"}, raw=raw, why="must be rejected")


def main():
    build()
    expected = {}
    for c in CONTROLS:
        path = os.path.join(HERE, c["name"] + ".json")
        if c["raw"] is not None:
            data = c["raw"]
        else:
            data = json.dumps(c["witness"])
        with open(path, "w", newline="\n") as fh:
            fh.write(data)
        exp = dict(c["expect"])
        w = c["witness"]
        parses = c["raw"] is None and not c["name"].startswith("bad_")
        if parses and w["n"] <= 20:
            b = bruteforce.as_strings(bruteforce.analyse(w, c["planar"]))
            if c["args"]:
                # test-threshold controls: brute force only for the values
                b.pop("status", None)
                b.pop("threshold", None)
            for k, val in b.items():
                if k in exp and exp[k] != val:
                    raise SystemExit("closed form and brute force disagree on %s.%s: %r vs %r"
                                     % (c["name"], k, exp[k], val))
                if k not in exp and k != "claim":
                    exp[k] = val
            exp["_bruteforce"] = True
        expected[c["name"]] = {"file": c["name"] + ".json", "args": c["args"],
                               "expect": exp, "why": c["why"]}
    # GW tight family: check the dual packing (1/3 on each triangle) by hand
    n, arcs, tris = k4_triangles()
    aset = set(map(tuple, arcs))
    load = [Fraction(0)] * n
    for t in tris:
        for i in range(3):
            assert (t[i], t[(i + 1) % 3]) in aset, "triangle is not a directed cycle"
        for v in t:
            load[v] += Fraction(1, 3)
    assert all(l <= 1 for l in load) and sum(Fraction(1, 3) for _ in tris) == 2
    with open(os.path.join(HERE, "expected.json"), "w", newline="\n") as fh:
        json.dump(expected, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print("wrote %d controls" % len(CONTROLS))


if __name__ == "__main__":
    main()
