#!/usr/bin/env python3
"""Stand-alone exact check of the witnesses (Python 3.8+, standard library only).

    python check.py                     # self-test, then checks every witness in witnesses/
    python check.py witnesses/H1-g6.json ...   # selected witness files
    python check.py --no-self-test ...  # skip the self-test

Every witness is a digraph D on vertices 0..n-1, given by its arcs, with a
claimed digirth bound g (uniform vertex weights).  For each witness this script
checks, with integers and fractions.Fraction only:

  1. D is simple: no loops, no repeated arcs, no 2-cycles (u->v and v->u);
  2. D is planar: W.embedding.json gives a cyclic order of the neighbours at
     every vertex of the underlying graph; we trace its faces and check Euler's
     formula V - E + F = 2 on every connected component.  A rotation system
     satisfying Euler's formula is an embedding in the sphere;
  3. the digirth (length of a shortest directed cycle), by BFS from every
     vertex; a shortest cycle is printed and re-checked arc by arc;
  4. alpha(D), the largest acyclic set (a vertex set inducing no directed
     cycle), exactly, by the branch and bound below; equivalently
     fvs(D) = n - alpha(D), the minimum directed feedback vertex set.  The
     acyclic set returned is re-checked by a topological sort, and for
     n <= BRUTE_MAX_N the value is confirmed by brute force;
  5. the ratio n / alpha(D).  It is a lower bound for the fractional
     dichromatic number chi_f(D) (Hochstaettler-Steiner Lemma 1; in LP terms,
     y = 1/alpha on every vertex is dual feasible), hence for the star
     dichromatic number, chi*(D) >= chi_f(D) (their Theorem 5).  It is
     compared with (g-1)/(g-2);
  6. for the equality witnesses (a "colouring" field): that the colouring
     c : V -> Z_{g-1} is an acyclic (g-1, g-2)-colouring, i.e. that the
     preimage of every window {i, ..., i+g-3} of g-2 cyclically consecutive
     colours induces an acyclic subdigraph.  A window misses exactly one
     colour, so this says each colour class is a feedback vertex set.  Then
     chi*(D) <= (g-1)/(g-2) by the definition of chi* (HS Def. 4, Prop. 4).

Branch and bound for fvs(D).  A node is a triple (K, X, U): K is kept and
induces an acyclic subdigraph, X is deleted, U is undecided.  Three safe rules
are applied until nothing changes; each keeps some minimum FVS consistent with
(K, X):
  R1  a vertex of U on a directed cycle of D[K + v] must be deleted;
  R2  a vertex of U on no directed cycle of D[K + U] can be kept;
  R3  a vertex v of U whose only in-neighbour (or only out-neighbour) in
      K + U is an undecided vertex u can be kept: every cycle through v also
      passes through u, so an FVS containing v stays an FVS, no larger, with
      u in place of v.
Lower bound: every directed cycle of D[K + U] has a vertex in U (K is
acyclic), and an FVS must delete one of them.  With the cycles of a list (all
directed cycles of D up to the largest length L for which there are at most
CYCLE_CAP of them, enumerated once), we greedily pack cycles whose U-parts are
pairwise disjoint (p1 of them: p1 more deletions needed), and cycles in which
every U-vertex is used at most twice (p2 of them: one deletion hits at most
two, so ceil(p2/2) more deletions needed).  A node with |X| + max(p1,
ceil(p2/2)) >= the best FVS found so far is closed.  Otherwise branch on the
vertex v of U with the largest in-degree times out-degree in D[K + U]: keep
v, or delete v.  The initial best is a greedy FVS.  The rules and the bound
only discard nodes that cannot beat the incumbent, so the search is exact;
the self-test compares it with brute force over all subsets.

Exit status 0 iff the self-test passes and every witness checks out:
"violation" witnesses with n / alpha > (g-1)/(g-2), equality witnesses with
n / alpha = (g-1)/(g-2) and a valid acyclic (g-1, g-2)-colouring.
"""
import hashlib
import json
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
WITNESS_DIR = os.path.join(HERE, "witnesses")
DEFAULT_NAMES = ["H1-g6", "H1-g7", "H1-g8"] + [f"C4coat-g{g}" for g in range(4, 11)]
CYCLE_CAP = 3000          # size of the cycle list used by the packing bound (any list is valid)
BRUTE_MAX_N = 24          # witnesses this small are also checked by brute force

try:
    popcount = int.bit_count            # Python 3.10+
except AttributeError:                  # pragma: no cover
    def popcount(x):
        return bin(x).count("1")


class Invalid(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Invalid(msg)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


# ---------------------------------------------------------------- digraph basics

class Digraph:
    def __init__(self, n, arcs):
        self.n = n
        self.arcs = arcs
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in arcs:
            self.out[u] |= 1 << v
            self.inn[v] |= 1 << u

    def reach(self, start, within):
        """Vertices reachable from the mask start by arcs inside the mask within
        (start itself included only if reached by an arc)."""
        seen, front = 0, start
        while front:
            nxt = 0
            for v in bits(front):
                nxt |= self.out[v]
            front = nxt & within & ~seen
            seen |= front
        return seen

    def on_cycle(self, v, within):
        """v lies on a directed cycle of D[within + v]."""
        return bool(self.reach(self.out[v] & within, within) & self.inn[v]) or \
            bool(self.out[v] & self.inn[v] & within)

    def acyclic(self, mask):
        """Kahn's algorithm on D[mask] (independent of the search code)."""
        verts = list(bits(mask))
        indeg = {v: popcount(self.inn[v] & mask) for v in verts}
        stack = [v for v in verts if indeg[v] == 0]
        seen = 0
        while stack:
            u = stack.pop()
            seen += 1
            for w in bits(self.out[u] & mask):
                indeg[w] -= 1
                if indeg[w] == 0:
                    stack.append(w)
        return seen == len(verts)

    def shortest_cycle(self, within):
        """A shortest directed cycle of D[within] as a vertex list, or None (BFS)."""
        best = None
        for s in bits(within):
            parent = {s: None}
            frontier = [s]
            found = None
            while frontier and found is None:
                nxt = []
                for u in frontier:
                    if self.out[u] >> s & 1:
                        found = u
                        break
                    for w in bits(self.out[u] & within):
                        if w not in parent:
                            parent[w] = u
                            nxt.append(w)
                frontier = nxt
            if found is not None:
                cyc = []
                u = found
                while u is not None:
                    cyc.append(u)
                    u = parent[u]
                cyc.reverse()
                if best is None or len(cyc) < len(best):
                    best = cyc
        return best


def digirth(D):
    """Length of a shortest directed cycle (None if acyclic), by BFS from every vertex."""
    cyc = D.shortest_cycle((1 << D.n) - 1)
    return (len(cyc), cyc) if cyc else (None, None)


def short_cycles(D, maxlen, cap=None):
    """Vertex masks of all directed cycles with at most maxlen vertices, each once
    (enumerated from its smallest vertex).  Returns None if there are more than cap."""
    out = []

    def extend(start, mask, last, length):
        for w in bits(D.out[last]):
            if w == start:
                out.append(mask)
                if cap is not None and len(out) > cap:
                    raise OverflowError
            elif w > start and not mask >> w & 1 and length < maxlen:
                extend(start, mask | 1 << w, w, length + 1)

    try:
        for s in range(D.n):
            extend(s, 1 << s, s, 1)
    except OverflowError:
        return None
    return out


def cycle_list(D, cap):
    """All directed cycles of length <= L, for the largest L with at most cap of them."""
    best, L = [], 2
    while L < D.n:
        cyc = short_cycles(D, L + 1, cap)
        if cyc is None:
            break
        best, L = cyc, L + 1
    return best, L


def cyclic_part(D, A):
    """The vertices of A lying on a directed cycle of D[A] (the nontrivial strong components)."""
    res, rest = 0, A
    while rest:
        v = (rest & -rest).bit_length() - 1
        fw = D.reach(1 << v, A)                  # reachable from v by at least one arc
        if fw >> v & 1:
            bw, front = 0, 1 << v                # vertices that reach v
            while front:
                nxt = 0
                for u in bits(front):
                    nxt |= D.inn[u]
                front = nxt & A & ~bw
                bw |= front
            scc = fw & bw
            res |= scc
            rest &= ~scc
        else:
            rest &= ~(1 << v)
    return res


def packing_bound(alive, U):
    """Lower bound on the number of U-vertices an FVS must still delete: max of a greedy
    packing of cycles with disjoint U-parts (one deletion each), and half of a greedy
    packing in which every U-vertex lies in at most two cycles (one deletion hits <= 2)."""
    used = p1 = 0
    once = twice = p2 = 0
    for cu in sorted({c & U for c in alive}, key=popcount):
        if not cu & used:
            used |= cu
            p1 += 1
        if not cu & twice:
            twice |= cu & once
            once |= cu
            p2 += 1
    return max(p1, (p2 + 1) // 2)


def min_fvs(D, cap=CYCLE_CAP):
    """Exact minimum directed FVS (unit weights) by branch and bound.
    Returns (size, deleted mask, nodes, number of listed cycles, their maximum length)."""
    n = D.n
    full = (1 << n) - 1
    cycles, L = cycle_list(D, cap) if cap else ([], 0)

    def degree_product(u, A):
        return popcount(D.inn[u] & A) * popcount(D.out[u] & A)

    # initial upper bound: greedy (delete a vertex of largest in*out degree until acyclic)
    X, A = 0, full
    while True:
        A = cyclic_part(D, A)
        if not A:
            break
        v = max(bits(A), key=lambda u: (degree_product(u, A), -u))
        X |= 1 << v
        A &= ~(1 << v)
    best = [popcount(X), X]
    nodes = [0]

    def search(K, X, U, alive):
        nodes[0] += 1
        changed = True
        while changed:                          # the safe rules
            changed = False
            for v in bits(U):                   # R1: v closes a cycle with K -> delete v
                if D.out[v] & K and D.inn[v] & K and D.on_cycle(v, K):
                    U &= ~(1 << v)
                    X |= 1 << v
                    changed = True
            A = K | U
            free = U & ~cyclic_part(D, A)       # R2: v on no cycle of D[K + U] -> keep v
            if free:
                K |= free
                U &= ~free
                A = K | U
                changed = True
            for v in bits(U):                   # R3: v's only in- (or out-) neighbour u is
                ins, outs = D.inn[v] & A, D.out[v] & A      # undecided -> keep v
                if (popcount(ins) == 1 and ins & U) or (popcount(outs) == 1 and outs & U):
                    U &= ~(1 << v)
                    K |= 1 << v
                    A = K | U
                    changed = True
        nx = popcount(X)
        if nx >= best[0]:
            return
        if not U:
            best[0], best[1] = nx, X
            return
        alive = [c for c in alive if not c & X]
        if nx + packing_bound(alive, U) >= best[0]:
            return
        A = K | U
        v = max(bits(U), key=lambda u: (degree_product(u, A), -u))
        b = 1 << v
        search(K | b, X, U & ~b, alive)         # keep v
        search(K, X | b, U & ~b, alive)         # delete v

    search(0, 0, full, cycles)
    return best[0], best[1], nodes[0], len(cycles), L


def brute_force_alpha(D):
    """Largest acyclic set, by trying all subsets from the largest size down (self-test only)."""
    from itertools import combinations
    for k in range(D.n, 0, -1):
        for S in combinations(range(D.n), k):
            if D.acyclic(sum(1 << v for v in S)):
                return k
    return 0


# ---------------------------------------------------------------- planarity

def check_rotation(n, edges, adj, rot):
    require(isinstance(rot, list) and len(rot) == n, "rotation system must list n vertices")
    for v in range(n):
        require(isinstance(rot[v], list) and all(type(u) is int for u in rot[v]), f"bad rotation at {v}")
        require(len(rot[v]) == len(set(rot[v])) and set(rot[v]) == set(bits(adj[v])),
                f"rotation at vertex {v} is not a cyclic order of its neighbours")
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    seen, faces = set(), []
    for u, v in edges:
        for dart in ((u, v), (v, u)):
            if dart in seen:
                continue
            face, d = [], dart
            while d not in seen:
                seen.add(d)
                face.append(d[0])
                a, b = d
                d = (b, rot[b][(pos[b][a] + 1) % len(rot[b])])
            require(d == dart, "face tracing did not close up")
            faces.append(face)
    comps = components(n, adj)
    for comp in comps:
        V = popcount(comp)
        E = sum(1 for u, v in edges if comp >> u & 1)
        F = sum(1 for face in faces if comp >> face[0] & 1) if E else 1
        require(V - E + F == 2, f"Euler fails on a component: V - E + F = {V - E + F}")
    return faces, len(comps)


def components(n, adj):
    comps, rest = [], (1 << n) - 1
    while rest:
        comp = front = rest & -rest
        while front:
            nb = 0
            for v in bits(front):
                nb |= adj[v]
            front = nb & ~comp
            comp |= front
        comps.append(comp)
        rest &= ~comp
    return comps


def undirected(n, arcs):
    adj = [0] * n
    for u, v in arcs:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


# ---------------------------------------------------------------- self-test

def named_digraphs():
    def cyc(k):
        return k, [(i, (i + 1) % k) for i in range(k)]

    tt5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    two = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    bowtie = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]
    # K4 with every edge u->v completed to a directed triangle u->v->x->u (GW's family)
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    gw = list(k4)
    for i, (u, v) in enumerate(k4):
        gw += [(v, 4 + i), (4 + i, u)]
    wheel = [(i, i % 5 + 1) for i in range(1, 6)] + [(0, i) for i in (1, 3)] + [(i, 0) for i in (2, 4, 5)]
    # (name, n, arcs, alpha) with alpha known by hand
    return [("directed C3", *cyc(3), 2), ("directed C7", *cyc(7), 6),
            ("transitive tournament TT5", 5, tt5, 5), ("two disjoint C3", 6, two, 4),
            ("bowtie (two C3 sharing a vertex)", 5, bowtie, 4),
            ("K4 with directed triangles", 10, gw, 7), ("wheel W5, mixed spokes", 6, wheel, 4)]


def rejects(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return True
    return False


def planarity_controls():
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    good = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]
    require(not rejects(check_rotation, 4, k4, undirected(4, k4), good), "control: K4 rotation rejected")
    bad = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    require(rejects(check_rotation, 4, k4, undirected(4, k4), bad), "control: non-planar rotation of K4 accepted")
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    rng = random.Random(5)
    for n, E in ((5, k5), (6, k33)):
        adj = undirected(n, E)
        for _ in range(200):                 # random rotations: all must fail Euler
            rot = [rng.sample(sorted(bits(adj[v])), popcount(adj[v])) for v in range(n)]
            require(rejects(check_rotation, n, E, adj, rot), "control: a K5/K3,3 rotation was accepted")


def random_digraph(rng):
    """A random simple digraph with n <= 14: a random orientation of a random graph on at
    most 11 vertices, half the time with a directed Hamiltonian cycle added (so that there
    are many cycles), then some arcs subdivided into directed paths (to exercise rule R3)."""
    n = rng.randint(1, 11)
    p = rng.choice([0.2, 0.3, 0.45, 0.6, 0.8])
    arcs = []
    if n >= 3 and rng.random() < 0.5:
        order = list(range(n))
        rng.shuffle(order)
        arcs = [(order[i], order[(i + 1) % n]) for i in range(n)]
    pairs = {frozenset(a) for a in arcs}
    for i in range(n):
        for j in range(i + 1, n):
            if frozenset((i, j)) not in pairs and rng.random() < p:
                arcs.append((i, j) if rng.random() < 0.5 else (j, i))
    out = []
    for u, v in arcs:
        if n < 14 and rng.random() < 0.3:
            out += [(u, n), (n, v)]
            n += 1
        else:
            out.append((u, v))
    perm = list(range(n))
    rng.shuffle(perm)
    return n, [(perm[u], perm[v]) for u, v in out]


def self_test(count=2000, seed=20261206):
    t0 = time.time()
    planarity_controls()
    for name, n, arcs, alpha in named_digraphs():
        D = Digraph(n, arcs)
        size, X = min_fvs(D)[:2]
        brute = brute_force_alpha(D)
        require(n - size == brute == alpha, f"self-test {name}: B&B {n - size}, brute force {brute}, expected {alpha}")
        require(D.acyclic(((1 << n) - 1) & ~X), f"self-test {name}: returned set is not acyclic")
    rng = random.Random(seed)
    for t in range(count):
        n, arcs = random_digraph(rng)
        D = Digraph(n, arcs)
        brute = brute_force_alpha(D)
        for cap in (0, 5, CYCLE_CAP):          # no cycle list, a short one, the default
            size, X = min_fvs(D, cap)[:2]
            require(D.acyclic(((1 << n) - 1) & ~X) and popcount(X) == size,
                    f"self-test random digraph {t}: returned set is not an FVS of size {size}")
            require(n - size == brute, f"self-test random digraph {t} (n = {n}): B&B {n - size}, brute force {brute}")
    print("self-test     planarity: a K4 rotation accepted; a bad K4 rotation and 400 random K5/K3,3"
          " rotations rejected by Euler's formula")
    print(f"self-test     B&B = brute force = hand value on {len(named_digraphs())} named digraphs;"
          f" B&B = brute force on {count} random digraphs with n <= 14, three cycle lists each"
          f" ({time.time() - t0:.1f} s)")


# ---------------------------------------------------------------- the witnesses

def listed_sha256(path):
    sums = os.path.join(os.path.dirname(path), "SHA256SUMS")
    if not os.path.exists(sums):
        return None
    name = os.path.basename(path)
    with open(sums, encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2 and parts[1].lstrip("*") == name:
                return parts[0]
    return None


def check(path):
    raw = open(path, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    rel = os.path.relpath(path, HERE).replace(os.sep, "/")
    print(f"== {rel}")
    print(f"   sha256        {digest}")
    listed = listed_sha256(path)
    if listed is not None:
        require(listed == digest, "sha256 differs from SHA256SUMS")
        print("   sha256        matches SHA256SUMS")
    data = json.loads(raw.decode("utf-8"))
    n, A, g = data["n"], data["arcs"], data["g"]
    require(type(n) is int and n >= 1 and type(g) is int and g >= 3, "bad n or g")
    equality = "colouring" in data
    if not equality:
        require(data.get("claim") == "hs-violation", "unknown witness kind")
        w = data.get("weights")
        require(isinstance(w, list) and len(w) == n and len(set(w)) == 1 and Fraction(w[0]) > 0,
                "this checker handles uniform weights only")

    arcs, seen = [], set()
    for a in A:
        require(isinstance(a, list) and len(a) == 2 and all(type(x) is int for x in a), f"bad arc {a!r}")
        u, v = a
        require(0 <= u < n and 0 <= v < n, f"arc {a} out of range")
        require(u != v, f"loop at {u}")
        require((u, v) not in seen, f"repeated arc {u}->{v}")
        require((v, u) not in seen, f"2-cycle {u}<->{v}")
        seen.add((u, v))
        arcs.append((u, v))
    D = Digraph(n, arcs)
    print(f"   digraph       n = {n}, m = {len(arcs)}, simple (no loops, repeated arcs or 2-cycles)")

    base = path[:-5] if path.endswith(".json") else path
    require(os.path.exists(base + ".embedding.json"), "no embedding file")
    with open(base + ".embedding.json", encoding="utf-8") as f:
        emb = json.load(f)
    adj = undirected(n, arcs)
    faces, ncomp = check_rotation(n, arcs, adj, emb["rotation"])
    lens = sorted({len(f) for f in faces})
    print(f"   planar        yes: rotation system, V - E + F = {n} - {len(arcs)} + {len(faces)} = 2"
          f" ({ncomp} component{'s' if ncomp > 1 else ''}; face lengths {lens})")

    dg, cyc = digirth(D)
    require(dg is not None, "D is acyclic")
    require(all(D.out[cyc[i]] >> cyc[(i + 1) % len(cyc)] & 1 for i in range(len(cyc))) and len(set(cyc)) == dg,
            "internal error: shortest cycle re-check failed")
    require(dg >= g, f"digirth {dg} < g = {g}")
    print(f"   digirth       {dg} (BFS from every vertex; a shortest cycle: {cyc})   >= g = {g}")

    t0 = time.time()
    fvs, X, nodes, ncyc, L = min_fvs(D)
    S = ((1 << n) - 1) & ~X
    require(D.acyclic(S), "internal error: returned set is not acyclic")
    alpha = n - fvs
    print(f"   alpha(D)      {alpha}   largest acyclic set, by branch and bound ({nodes} nodes,"
          f" {ncyc} cycles of length <= {L}, {time.time() - t0:.1f} s); fvs(D) = {fvs}")
    print(f"                 a minimum FVS: {list(bits(X))}")
    if n <= BRUTE_MAX_N:
        t0 = time.time()
        require(brute_force_alpha(D) == alpha, "brute force disagrees with the branch and bound")
        print(f"   brute force   alpha(D) = {alpha} confirmed: no acyclic set among all subsets of size"
              f" > {alpha}, and one of size {alpha} ({time.time() - t0:.1f} s)")
    ratio, thr = Fraction(n, alpha), Fraction(g - 1, g - 2)
    print(f"   chi_f >=      n / alpha = {n}/{alpha} = {ratio} = {float(ratio):.6f}"
          f"   threshold (g-1)/(g-2) = {thr} = {float(thr):.6f}")

    if not equality:
        ok = ratio > thr
        print(f"   verdict       chi*(D) >= chi_f(D) >= {ratio} {'>' if ok else '<='} {thr}:"
              f" {'REFUTES' if ok else 'does not refute'} Hochstaettler-Steiner Conjecture 2 for g = {g}")
        return ok

    col = data["colouring"]
    k, d = g - 1, g - 2
    require(isinstance(col, list) and len(col) == n and all(type(c) is int and 0 <= c < k for c in col),
            f"colouring must map V to Z_{k}")
    for i in range(k):
        window = {(i + j) % k for j in range(d)}
        mask = sum(1 << v for v in range(n) if col[v] in window)
        require(D.acyclic(mask), f"colours {sorted(window)} induce a directed cycle")
    sizes = [col.count(c) for c in range(k)]
    print(f"   colouring     acyclic ({k},{d})-colouring: each of the {k} windows of {d} consecutive colours"
          f" induces an acyclic subdigraph, i.e. each colour class is an FVS (class sizes {sizes})")
    ok = ratio == thr
    print(f"   verdict       {thr} <= chi_f(D) <= chi*(D) <= {thr}: chi*(D) = chi_f(D) = (g-1)/(g-2)"
          f" for digirth {dg} = g" if ok and dg == g else
          f"   verdict       ratio {ratio} differs from {thr}")
    return ok and dg == g


def main(argv):
    args = [a for a in argv if a != "--no-self-test"]
    t0 = time.time()
    try:
        if "--no-self-test" not in argv:
            self_test()
            print()
    except Invalid as e:
        print(f"SELF-TEST FAILED: {e}")
        return 1
    paths = args or [os.path.join(WITNESS_DIR, nm + ".json") for nm in DEFAULT_NAMES]
    result = {}
    for p in paths:
        try:
            result[p] = check(p)
        except (Invalid, KeyError, ValueError, OSError) as e:
            print(f"   INVALID: {e}")
            result[p] = False
        print()
    failed = [os.path.basename(p) for p, r in result.items() if not r]
    if failed:
        print("FAILED: " + ", ".join(failed))
        return 1
    print(f"ALL OK: {len(result)} witness(es) checked in {time.time() - t0:.0f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
