"""pytest suite for verifier A (run from verifier-a/:  python -m pytest -q tests)."""

import json
import os
import random
import subprocess
import sys
from fractions import Fraction

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "controls"))
sys.path.insert(0, os.path.join(ROOT, "bench"))
import bruteforce as B  # noqa: E402
import gen as G  # noqa: E402
import verify as V  # noqa: E402


def outsets(n, arcs):
    out = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v)
    return out


def undirected(n, arcs):
    und = [set() for _ in range(n)]
    for u, v in arcs:
        und[u].add(v)
        und[v].add(u)
    return und


# ---------------------------------------------------------------- controls

def test_controls_pass():
    p = subprocess.run([sys.executable, os.path.join(ROOT, "controls", "run_controls.py")],
                       capture_output=True, text=True)
    assert p.returncode == 0, p.stdout[-3000:]


def test_cli_prints_one_json_object():
    path = os.path.join(ROOT, "controls", "gw_k4_triangles_uniform.json")
    p = subprocess.run([sys.executable, os.path.join(ROOT, "verify.py"), path],
                       capture_output=True, text=True)
    lines = [l for l in p.stdout.splitlines() if l.strip()]
    assert len(lines) == 1
    v = json.loads(lines[0])
    assert v["status"] == "NOT_VIOLATED" and v["gap"] == "3/2"


# ---------------------------------------------------- brute-force differential

def test_stress_against_bruteforce():
    import stress_bruteforce as S
    rng = random.Random(11)
    for _ in range(250):
        wit, planar = S.random_case(rng, 13)
        _, bad = S.compare(wit, planar)
        assert not bad, (wit, bad)


@pytest.mark.parametrize("n", [16, 17, 18])
def test_full_verdict_n16_18(n):
    import stress_bruteforce as S
    rng = random.Random(100 + n)
    for _ in range(2):
        arcs = G.random_planar_digraph(n, rng, flips=10 * n)
        wit = G.hs_witness(n, arcs, G.random_weights(n, rng, "int"), 3)
        _, bad = S.compare(wit, True)
        assert not bad
        x = [str(Fraction(1, 3))] * n
        wit = G.gw_witness(n, arcs, G.random_weights(n, rng, "int"), x)
        _, bad = S.compare(wit, True)
        assert not bad


# ------------------------------------------------------ the two M algorithms

def _families(rng):
    yield "tri", G.random_planar_digraph(40, rng, flips=400), 40
    yield "tri60", G.random_planar_digraph(60, rng, flips=600), 60
    yield "dg4", G.random_digirth4(50, rng, flips=500), 50
    n, a = G.grid_face_cyclic(6, 8)
    yield "grid", a, n
    n, a = G.tri_lattice_face_cyclic(6, 8)
    yield "trilat", a, n
    n, a = G.tri_cylinder_face_cyclic(4, 8)
    yield "cyl", a, n


@pytest.mark.parametrize("kind", ["uniform", "int", "rational"])
def test_dp_equals_bb_midsize(kind):
    rng = random.Random(7)
    for name, arcs, n in _families(rng):
        out = outsets(n, arcs)
        L, W = V.scale_weights([V.parse_rational(s) for s in G.random_weights(n, rng, kind)])
        b1, S1, _ = V.max_acyclic_dp(n, out, W)
        b2, S2, _ = V.max_acyclic_bb(n, out, W)
        assert b1 == b2, name
        for S in (S1, S2):
            assert V.is_acyclic_set(n, out, S)
            assert sum(W[v] for v in S) == b1


def test_dp_pruning_does_not_change_value():
    rng = random.Random(3)
    for _ in range(6):
        n = 30
        arcs = G.random_planar_digraph(n, rng, flips=300)
        out = outsets(n, arcs)
        W = [rng.randint(0, 4) for _ in range(n)]
        V.DP_PRUNE = False
        try:
            a = V.max_acyclic_dp(n, out, W)[0]
        finally:
            V.DP_PRUNE = True
        assert a == V.max_acyclic_dp(n, out, W)[0]


def test_algorithms_on_nonplanar_random():
    rng = random.Random(5)
    for _ in range(40):
        n = rng.randint(2, 13)
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.45:
                    arcs.append((u, v) if rng.random() < 0.5 else (v, u))
        out = outsets(n, arcs)
        W = [rng.randint(0, 3) for _ in range(n)]
        if not any(W):
            W[0] = 1
        wit = {"claim": "hs-violation", "n": n, "arcs": [list(a) for a in arcs], "g": 3,
               "weights": [str(w) for w in W]}
        bf = B.analyse(wit, False)
        assert V.max_acyclic_dp(n, out, W)[0] == bf["max_acyclic"]
        assert V.max_acyclic_bb(n, out, W)[0] == bf["max_acyclic"]


def test_disagreement_is_error(monkeypatch):
    raw = open(os.path.join(ROOT, "controls", "c5_uniform_g5.json"), "rb").read()
    real = V.max_acyclic_bb
    monkeypatch.setattr(V, "max_acyclic_bb", lambda n, out, W, node_limit=None:
                        (lambda r: (r[0] - 1, r[1][1:], r[2]))(real(n, out, W)))
    v = V.verify_bytes(raw)
    assert v["status"] == "ERROR"


def test_violation_rechecked_by_both(monkeypatch):
    monkeypatch.setattr(V, "DP_AUTO_WIDTH", -1)  # auto would run B&B only
    raw = open(os.path.join(ROOT, "controls", "gw_k4_triangles_uniform.json"), "rb").read()
    v = V.verify_bytes(raw, test_threshold=Fraction(4, 3))
    assert v["status"] == "VIOLATED"
    assert v["certificates"]["max_acyclic"]["algorithms"] == ["dp", "bb"]
    v = V.verify_bytes(raw)
    assert v["status"] == "NOT_VIOLATED"
    assert v["certificates"]["max_acyclic"]["algorithms"] == ["bb"]


# ---------------------------------------------------------------- planarity

def _k(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def test_planar_families_certified():
    rng = random.Random(2)
    cases = []
    for n in (3, 5, 10, 30, 60):
        cases.append((n, [tuple(a) for a in G.random_planar_digraph(n, rng, flips=10 * n)]))
    for f in (G.grid_face_cyclic, G.tri_lattice_face_cyclic, G.tri_cylinder_face_cyclic):
        n, a = f(5, 7)
        cases.append((n, [tuple(x) for x in a]))
    cases.append((4, _k(4)))
    for n, arcs in cases:
        planar, cert = V.planarity(n, undirected(n, arcs))
        assert planar and cert["type"] == "embedding"


@pytest.mark.parametrize("name,n,edges,kind", [
    ("K5", 5, _k(5), "K5"),
    ("K33", 6, [(i, 3 + j) for i in range(3) for j in range(3)], "K3,3"),
    ("K6", 6, _k(6), None),
    ("Petersen", 10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
     + [(i, i + 5) for i in range(5)], "K3,3"),
])
def test_nonplanar_certified(name, n, edges, kind):
    planar, cert = V.planarity(n, undirected(n, edges))
    assert not planar
    if kind:
        assert cert["kind"] == kind
    V.check_kuratowski(n, [tuple(e) for e in cert["edges"]])


def test_triangulation_plus_edge_nonplanar():
    rng = random.Random(4)
    for _ in range(5):
        n = 20
        edges = set(map(tuple, G.random_triangulation(n, rng, flips=200)))
        while True:
            u, v = rng.sample(range(n), 2)
            if (min(u, v), max(u, v)) not in edges:
                break
        edges.add((min(u, v), max(u, v)))
        planar, cert = V.planarity(n, undirected(n, edges))
        assert not planar


def test_rotation_checker_rejects_bad_rotation():
    adj = undirected(4, _k(4))
    good = V.dmp_planar_rotation(4, adj)
    V.check_rotation_system(4, adj, good)
    bad = dict(good)
    bad[0] = list(reversed(good[0]))
    with pytest.raises(V.VerifierError):
        V.check_rotation_system(4, adj, bad)
    bad = dict(good)
    bad[0] = good[0][:-1]
    with pytest.raises(V.VerifierError):
        V.check_rotation_system(4, adj, bad)


def test_kuratowski_checker_rejects():
    k5 = _k(5)
    with pytest.raises(V.VerifierError):
        V.check_kuratowski(5, k5[:-1])
    with pytest.raises(V.VerifierError):
        V.check_kuratowski(6, k5 + [(4, 5)])


# ---------------------------------------------------- digirth and LP checks

def _random_digraph(rng, n, p):
    arcs = []
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                arcs.append((u, v) if rng.random() < 0.5 else (v, u))
    return arcs


def test_digirth_against_bruteforce():
    rng = random.Random(8)
    for _ in range(120):
        n = rng.randint(1, 11)
        arcs = _random_digraph(rng, n, rng.choice([0.2, 0.4, 0.7]))
        wit = {"claim": "hs-violation", "n": n, "arcs": [list(a) for a in arcs], "g": 3,
               "weights": ["1"] * n}
        bf = B.analyse(wit, True)
        dg, _ = V.digirth(n, outsets(n, arcs))
        assert (dg if dg is not None else "inf") == bf["digirth"]


def test_min_cycle_against_bruteforce():
    rng = random.Random(9)
    for _ in range(120):
        n = rng.randint(1, 11)
        arcs = _random_digraph(rng, n, rng.choice([0.3, 0.6]))
        X = [Fraction(rng.randint(0, 4), rng.randint(1, 3)) for _ in range(n)]
        wit = {"claim": "gw-dfvs-violation", "n": n, "arcs": [list(a) for a in arcs],
               "weights": ["1"] * n, "lp_point": [str(x) for x in X]}
        bf = B.analyse(wit, True)
        mc, cyc = V.min_weight_cycle(n, outsets(n, arcs), X)
        assert mc == bf["min_cycle_x"]


def test_lp_boundary_exact():
    n, arcs = G.tri_lattice_face_cyclic(4, 5)
    w = ["1"] * n
    v = V.verify_bytes(G.dumps(G.gw_witness(n, arcs, w, ["1/3"] * n)))
    assert v["lp_feasible"] is True and v["min_cycle_x"] == "1"
    x = ["1/3"] * n
    x[6] = "333/1000"  # an interior vertex: its triangles drop below 1
    v = V.verify_bytes(G.dumps(G.gw_witness(n, arcs, w, x)))
    assert v["lp_feasible"] is False and v["status"] == "INVALID"


# ----------------------------------------------------------------- parsing

@pytest.mark.parametrize("s,ok", [("0", True), ("3", True), ("10/5", True), ("2/3", True),
                                  ("-1", False), ("01", False), ("1/0", False), ("1.5", False),
                                  ("1e3", False), ("+1", False), ("", False), ("1/", False),
                                  (" 1", False), ("1/2/3", False)])
def test_parse_rational(s, ok):
    if ok:
        V.parse_rational(s)
    else:
        with pytest.raises(V.InvalidWitness):
            V.parse_rational(s)


def test_lp_point_negative_parses_as_infeasible():
    assert V.parse_rational("-1/2", allow_negative=True) == Fraction(-1, 2)
    with pytest.raises(V.InvalidWitness):
        V.parse_rational("-0", allow_negative=True)


def test_deterministic():
    raw = open(os.path.join(ROOT, "controls", "tri4x4_face_cyclic_g3.json"), "rb").read()
    assert V.verify_bytes(raw) == V.verify_bytes(raw)


def test_threshold_is_strict():
    n, arcs = 3, [[0, 1], [1, 2], [2, 0]]
    v = V.verify_bytes(G.dumps(G.hs_witness(n, arcs, ["1"] * 3, 3)), test_threshold=Fraction(3, 2))
    assert v["ratio"] == "3/2" and v["status"] == "NOT_VIOLATED"
