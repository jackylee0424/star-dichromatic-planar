#!/usr/bin/env python3
"""Verifier A for targets/directed-fvs (see ../SPEC.md).

Claims
  hs-violation       Hochstaettler-Steiner, arXiv:1809.00142, Conjecture 2:
                     a planar simple digraph of digirth >= g and weights y >= 0
                     with  y(V) / M(y)  >  (g-1)/(g-2).
  gw-dfvs-violation  Goemans-Williamson, Conjecture 8 (D-FVS part): a planar
                     simple digraph, integer weights w >= 0 and an LP-feasible
                     x with  (w(V) - M(w)) / sum w x  >  3/2.

M(y) = max y(S) over vertex sets S inducing an acyclic subdigraph.

Usage
    python verify.py witness.json [--method auto|dp|bb|both] [--verbose]
    python verify.py witness.json --test-threshold 4/3     (test-only knob)

Prints exactly one JSON verdict on stdout.  Standard library only; every
decision uses Python integers or fractions.Fraction.

Components
  * strict parser (no floats, no unknown or duplicate keys, exact shapes);
  * simple digraph: no loops, no repeated arcs, no 2-cycles;
  * planarity of the underlying graph: Demoucron-Malgrange-Pertuiset on each
    biconnected block, merged into a rotation system, then checked
    independently (every rotation is a cyclic order of N(v); face tracing
    gives V - E + F = 2 on every component).  Non-planar input yields an
    edge-minimal non-planar subgraph that is checked directly to be a
    subdivision of K5 or K3,3;
  * digirth: BFS from every vertex; the shortest cycle is re-checked;
  * M(y): two exact algorithms that must agree
      - DP over a nice tree decomposition of each strong component; a state
        is the set of bag vertices in S plus the reachability relation
        (transitive closure) among them in the partial subdigraph below;
      - branch and bound on bitmasks: forced exclusions (a vertex closing a
        cycle with the included set), safe inclusions (a vertex on no cycle
        of the residual digraph), splitting into strong components, and an
        upper bound from a greedy weighted cycle packing (LP duality);
    the maximising set is re-checked acyclic by a topological sort;
  * gw LP feasibility: x >= 0 and the minimum x-weight directed cycle >= 1,
    by exact Dijkstra on the split graph (v_in -> v_out of length x_v) from
    every vertex; the Dijkstra labels are re-checked as a feasible potential
    (a dual certificate) and the minimising cycle is re-checked.
"""

import hashlib
import heapq
import json
import sys
import time
from collections import deque
from fractions import Fraction

CLAIM_HS = "hs-violation"
CLAIM_GW = "gw-dfvs-violation"
GW_THRESHOLD = Fraction(3, 2)
REQUIRED = {
    CLAIM_HS: {"claim", "n", "arcs", "g", "weights"},
    CLAIM_GW: {"claim", "n", "arcs", "weights", "lp_point"},
}
OPTIONAL = {"note"}

# DP is run in `auto` mode when the decomposition width of every strong
# component is at most this (the state count grows with the number of
# partial orders on a bag, so wide bags are slow).
DP_AUTO_WIDTH = 15
LAST_TIMINGS = {}

sys.setrecursionlimit(100000)


class InvalidWitness(Exception):
    pass


class VerifierError(Exception):
    pass


class NodeLimit(Exception):
    pass


def frac_str(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def popcount(m):
    return bin(m).count("1")


# ---------------------------------------------------------------------------
# Parsing
# ---------------------------------------------------------------------------

def _reject_constant(name):
    raise InvalidWitness("non-finite JSON constant %s" % name)


def _reject_float(s):
    raise InvalidWitness("JSON float %s not allowed" % s)


def _no_dup_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise InvalidWitness("duplicate JSON key %r" % k)
        d[k] = v
    return d


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def parse_rational(s, allow_negative=False, what="value"):
    """'p' or 'p/q' (optionally '-p/q'): decimal digits, no leading zeros
    (except the single digit 0), q > 0."""
    if not isinstance(s, str):
        raise InvalidWitness("%s %r is not a string" % (what, s))
    neg = s.startswith("-")
    body = s[1:] if neg else s
    parts = body.split("/")
    if len(parts) not in (1, 2):
        raise InvalidWitness("%s %r is not of the form p/q" % (what, s))
    for i, p in enumerate(parts):
        if not p or not all("0" <= c <= "9" for c in p):
            raise InvalidWitness("%s %r is not of the form p/q" % (what, s))
        if len(p) > 1 and p[0] == "0":
            raise InvalidWitness("%s %r has leading zeros" % (what, s))
        if i == 1 and p == "0":
            raise InvalidWitness("%s %r has zero denominator" % (what, s))
    val = Fraction(int(parts[0]), int(parts[1]) if len(parts) == 2 else 1)
    if neg:
        if not allow_negative:
            raise InvalidWitness("%s %r is negative" % (what, s))
        if val == 0:
            raise InvalidWitness("%s %r is a signed zero" % (what, s))
        val = -val
    return val


def parse_witness(raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise InvalidWitness("witness is not UTF-8")
    try:
        obj = json.loads(text, object_pairs_hook=_no_dup_pairs,
                         parse_float=_reject_float, parse_constant=_reject_constant)
    except json.JSONDecodeError as e:
        raise InvalidWitness("bad JSON: %s" % e)
    if not isinstance(obj, dict):
        raise InvalidWitness("top level is not a JSON object")
    claim = obj.get("claim")
    if claim not in REQUIRED:
        raise InvalidWitness("claim must be %r or %r" % (CLAIM_HS, CLAIM_GW))
    keys = set(obj)
    req = REQUIRED[claim]
    if keys - req - OPTIONAL:
        raise InvalidWitness("unknown keys for %s: %s" % (claim, sorted(keys - req - OPTIONAL)))
    if req - keys:
        raise InvalidWitness("missing keys %s" % sorted(req - keys))
    if "note" in obj and not isinstance(obj["note"], str):
        raise InvalidWitness("note must be a string")
    n = obj["n"]
    if not _is_int(n) or n < 1:
        raise InvalidWitness("n must be a positive integer")
    arcs = obj["arcs"]
    if not isinstance(arcs, list):
        raise InvalidWitness("arcs must be a list")
    A = []
    for a in arcs:
        if not isinstance(a, list) or len(a) != 2 or not all(_is_int(x) for x in a):
            raise InvalidWitness("arc %r is not a pair of integers" % (a,))
        u, v = a
        if not (0 <= u < n and 0 <= v < n):
            raise InvalidWitness("arc %r has an endpoint outside 0..n-1" % (a,))
        A.append((u, v))
    weights = obj["weights"]
    if not isinstance(weights, list) or len(weights) != n:
        raise InvalidWitness("weights must be a list of length n")
    Y = [parse_rational(s, what="weight") for s in weights]
    g = None
    X = None
    if claim == CLAIM_HS:
        g = obj["g"]
        if not _is_int(g) or g < 3:
            raise InvalidWitness("g must be an integer >= 3")
    else:
        for y in Y:
            if y.denominator != 1:
                raise InvalidWitness("gw weights must be integers (got %s)" % frac_str(y))
        lp = obj["lp_point"]
        if not isinstance(lp, list) or len(lp) != n:
            raise InvalidWitness("lp_point must be a list of length n")
        X = [parse_rational(s, allow_negative=True, what="lp_point entry") for s in lp]
    return claim, n, A, g, Y, X


def check_simple(n, A):
    """(simple, reason, out-adjacency sets, undirected adjacency sets)."""
    out = [set() for _ in range(n)]
    for u, v in A:
        if u == v:
            return False, "loop at %d" % u, None, None
        if v in out[u]:
            return False, "repeated arc %d->%d" % (u, v), None, None
        if u in out[v]:
            return False, "2-cycle %d<->%d" % (u, v), None, None
        out[u].add(v)
    und = [set() for _ in range(n)]
    for u, v in A:
        und[u].add(v)
        und[v].add(u)
    return True, None, out, und


def scale_weights(Y):
    """Common denominator L and integer weights W = L*Y."""
    L = 1
    for y in Y:
        d = y.denominator
        L = L * d // _gcd(L, d)
    W = [y.numerator * (L // y.denominator) for y in Y]
    for w, y in zip(W, Y):
        if Fraction(w, L) != y:
            raise VerifierError("weight scaling failed")
    return L, W


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------------------
# Digirth (BFS from every vertex) and acyclicity (topological sort)
# ---------------------------------------------------------------------------

def digirth(n, out):
    """(length of a shortest directed cycle or None if acyclic, the cycle)."""
    inn = [[] for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            inn[v].append(u)
    best = None
    best_cycle = None
    for s in range(n):
        dist = {s: 0}
        par = {s: None}
        q = deque([s])
        while q:
            x = q.popleft()
            if best is not None and dist[x] + 1 >= best:
                break
            for y in sorted(out[x]):
                if y not in dist:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    q.append(y)
        for u in inn[s]:
            if u in dist and (best is None or dist[u] + 1 < best):
                best = dist[u] + 1
                cyc = [u]
                while par[cyc[-1]] is not None:
                    cyc.append(par[cyc[-1]])
                best_cycle = cyc[::-1]  # s ... u, then u -> s closes it
    if best_cycle is not None:
        L = len(best_cycle)
        if L != best or len(set(best_cycle)) != L:
            raise VerifierError("shortest cycle certificate malformed")
        for i in range(L):
            if best_cycle[(i + 1) % L] not in out[best_cycle[i]]:
                raise VerifierError("shortest cycle certificate uses a non-arc")
    return best, best_cycle


def is_acyclic_set(n, out, S):
    """Kahn's topological sort on D[S]."""
    Ss = set(S)
    if len(Ss) != len(S) or any(not (0 <= v < n) for v in Ss):
        return False
    indeg = {v: 0 for v in Ss}
    for u in Ss:
        for v in out[u]:
            if v in Ss:
                indeg[v] += 1
    q = deque(v for v in Ss if indeg[v] == 0)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in out[u]:
            if v in Ss:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return seen == len(Ss)


# ---------------------------------------------------------------------------
# Planarity of the underlying graph
# ---------------------------------------------------------------------------

def biconnected_blocks(n, adj):
    """Edge lists of the biconnected blocks (Hopcroft-Tarjan, iterative)."""
    index = [-1] * n
    low = [0] * n
    counter = 0
    blocks = []
    estack = []
    for s in range(n):
        if index[s] != -1:
            continue
        index[s] = low[s] = counter
        counter += 1
        stack = [(s, -1, iter(sorted(adj[s])))]
        while stack:
            v, parent, it = stack[-1]
            advanced = False
            for w in it:
                if index[w] == -1:
                    estack.append((v, w))
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append((w, v, iter(sorted(adj[w]))))
                    advanced = True
                    break
                elif w != parent and index[w] < index[v]:
                    estack.append((v, w))
                    if index[w] < low[v]:
                        low[v] = index[w]
            if advanced:
                continue
            stack.pop()
            if stack:
                u = stack[-1][0]
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] >= index[u]:
                    block = []
                    while True:
                        e = estack.pop()
                        block.append(e)
                        if e == (u, v):
                            break
                    blocks.append(block)
    seen = set()
    for b in blocks:
        for u, v in b:
            key = (min(u, v), max(u, v))
            if key in seen:
                raise VerifierError("edge in two blocks")
            seen.add(key)
    if len(seen) != sum(len(a) for a in adj) // 2:
        raise VerifierError("block decomposition misses edges")
    return blocks


def _find_cycle(adj, verts):
    root = verts[0]
    parent = {root: None}
    depth = {root: 0}
    q = deque([root])
    order = []
    while q:
        v = q.popleft()
        order.append(v)
        for w in sorted(adj[v]):
            if w not in parent:
                parent[w] = v
                depth[w] = depth[v] + 1
                q.append(w)
    for v in order:
        for w in sorted(adj[v]):
            if parent[v] != w and parent[w] != v:
                a, b = v, w
                pa, pb = [a], [b]
                while depth[a] > depth[b]:
                    a = parent[a]
                    pa.append(a)
                while depth[b] > depth[a]:
                    b = parent[b]
                    pb.append(b)
                while a != b:
                    a = parent[a]
                    pa.append(a)
                    b = parent[b]
                    pb.append(b)
                return pa + pb[-2::-1]
    raise VerifierError("no cycle found in block")


def dmp_embed_block(block_edges):
    """Faces (consistently oriented vertex cycles) of a planar embedding of
    a 2-connected block, or None when DMP finds a fragment with no admissible
    face (which happens iff the block is non-planar)."""
    adj = {}
    for u, v in block_edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    verts = sorted(adj)
    cyc = _find_cycle(adj, verts)
    if len(set(cyc)) != len(cyc) or len(cyc) < 3:
        raise VerifierError("initial cycle malformed")
    emb_v = set(cyc)
    emb_e = set()
    for i in range(len(cyc)):
        a, b = cyc[i], cyc[(i + 1) % len(cyc)]
        if b not in adj[a]:
            raise VerifierError("initial cycle uses a non-edge")
        emb_e.add((min(a, b), max(a, b)))
    faces = [list(cyc), list(reversed(cyc))]
    all_e = set((min(u, v), max(u, v)) for u, v in block_edges)
    while len(emb_e) < len(all_e):
        frags = []
        for e in sorted(all_e - emb_e):
            if e[0] in emb_v and e[1] in emb_v:
                frags.append((frozenset(e), "chord", e))
        seen = set()
        for s in verts:
            if s in emb_v or s in seen:
                continue
            comp = {s}
            q = deque([s])
            seen.add(s)
            atts = set()
            while q:
                x = q.popleft()
                for y in adj[x]:
                    if y in emb_v:
                        atts.add(y)
                    elif y not in seen:
                        seen.add(y)
                        comp.add(y)
                        q.append(y)
            frags.append((frozenset(atts), "comp", comp))
        face_sets = [set(f) for f in faces]
        choice = None
        for atts, kind, data in frags:
            if len(atts) < 2:
                raise VerifierError("fragment with <2 attachments in a block")
            adm = [i for i, fs in enumerate(face_sets) if atts <= fs]
            if not adm:
                return None
            if len(adm) == 1:
                choice = (atts, kind, data, adm[0])
                break
            if choice is None:
                choice = (atts, kind, data, adm[0])
        atts, kind, data, fi = choice
        if kind == "chord":
            path = [data[0], data[1]]
        else:
            comp = data
            a, b = sorted(atts)[:2]
            prev = {}
            q = deque()
            for c in sorted(adj[a]):
                if c in comp:
                    prev[c] = a
                    q.append(c)
            end = None
            while q:
                x = q.popleft()
                if b in adj[x]:
                    end = x
                    break
                for y in sorted(adj[x]):
                    if y in comp and y not in prev:
                        prev[y] = x
                        q.append(y)
            if end is None:
                raise VerifierError("no path through fragment")
            rev = [b, end]
            while prev[rev[-1]] != a:
                rev.append(prev[rev[-1]])
            rev.append(a)
            path = rev[::-1]
        f = faces[fi]
        i = f.index(path[0])
        f = f[i:] + f[:i]
        j = f.index(path[-1])
        # split face f = (a ... b ...) by the path a -> ... -> b
        face1 = f[:j + 1] + path[-2:0:-1]
        face2 = f[j:] + [f[0]] + path[1:-1]
        faces[fi] = face1
        faces.append(face2)
        for k in range(len(path) - 1):
            a, b = path[k], path[k + 1]
            emb_e.add((min(a, b), max(a, b)))
        emb_v.update(path)
    return faces


def _block_rotation(faces):
    """sigma_v(u) = w for consecutive u -> v -> w on an oriented face."""
    sigma = {}
    for f in faces:
        L = len(f)
        for i in range(L):
            u, v, w = f[i - 1], f[i], f[(i + 1) % L]
            d = sigma.setdefault(v, {})
            if u in d:
                raise VerifierError("dart used twice in block faces")
            d[u] = w
    rot = {}
    for v, d in sigma.items():
        start = min(d)
        seq = [start]
        x = d[start]
        while x != start:
            seq.append(x)
            x = d[x]
            if len(seq) > len(d):
                raise VerifierError("rotation is not a cycle")
        if len(seq) != len(d):
            raise VerifierError("rotation at %d is not a single cycle" % v)
        rot[v] = seq
    return rot


def check_rotation_system(n, adj, rotation):
    """Independent check that `rotation` is a plane embedding: rotations are
    cyclic orders of N(v), and V - E + F = 2 on every component (genus 0).
    Returns (faces, components); raises VerifierError otherwise."""
    nxt = {}
    for v in range(n):
        seq = rotation.get(v, [])
        if sorted(seq) != sorted(adj[v]) or len(set(seq)) != len(seq):
            raise VerifierError("rotation at %d is not a permutation of N(v)" % v)
        for i, u in enumerate(seq):
            nxt[(v, u)] = seq[(i + 1) % len(seq)]
    face_of = {}
    nfaces = 0
    for u in range(n):
        for v in adj[u]:
            if (u, v) in face_of:
                continue
            d = (u, v)
            while d not in face_of:
                face_of[d] = nfaces
                a, b = d
                d = (b, nxt[(b, a)])
            if d != (u, v):
                raise VerifierError("face tracing is not a permutation")
            nfaces += 1
    comp = [-1] * n
    ncomp = 0
    for s in range(n):
        if comp[s] != -1:
            continue
        comp[s] = ncomp
        st = [s]
        while st:
            x = st.pop()
            for y in adj[x]:
                if comp[y] == -1:
                    comp[y] = ncomp
                    st.append(y)
        ncomp += 1
    V = [0] * ncomp
    E = [0] * ncomp
    F = [0] * ncomp
    for v in range(n):
        V[comp[v]] += 1
        E[comp[v]] += len(adj[v])
    face_comp = {}
    for (u, v), fid in face_of.items():
        face_comp[fid] = comp[u]
    for fid, c in face_comp.items():
        F[c] += 1
    total = 0
    for c in range(ncomp):
        E[c] //= 2
        if E[c] == 0:
            F[c] = 1
        if V[c] - E[c] + F[c] != 2:
            raise VerifierError("Euler check failed: V-E+F=%d" % (V[c] - E[c] + F[c]))
        total += F[c]
    return total, ncomp


def dmp_planar_rotation(n, adj):
    """A rotation system, or None if DMP says non-planar (unverified; the
    caller certifies either outcome)."""
    m = sum(len(a) for a in adj) // 2
    if n >= 3 and m > 3 * n - 6:
        return None
    blocks = biconnected_blocks(n, adj)
    rotation = {v: [] for v in range(n)}
    for b in blocks:
        if len(b) == 1:
            u, v = b[0]
            rotation[u].append(v)
            rotation[v].append(u)
            continue
        faces = dmp_embed_block(b)
        if faces is None:
            return None
        for v, seq in _block_rotation(faces).items():
            rotation[v].extend(seq)
    return rotation


def _adj_from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def kuratowski_subgraph(n, edges):
    cur = sorted((min(u, v), max(u, v)) for u, v in edges)
    keep = list(cur)
    for e in cur:
        trial = [f for f in keep if f != e]
        if dmp_planar_rotation(n, _adj_from_edges(n, trial)) is None:
            keep = trial
    return keep


def check_kuratowski(n, edges):
    """Direct check that `edges` form a subdivision of K5 or K3,3."""
    adj = _adj_from_edges(n, edges)
    used = [v for v in range(n) if adj[v]]
    deg = {v: len(adj[v]) for v in used}
    if any(d < 2 for d in deg.values()):
        raise VerifierError("Kuratowski candidate has a vertex of degree 1")
    branch = sorted(v for v in used if deg[v] >= 3)
    bset = set(branch)
    seen_edges = set()
    pairs = []
    for b in branch:
        for first in sorted(adj[b]):
            e0 = (min(b, first), max(b, first))
            if e0 in seen_edges:
                continue
            prev, cur = b, first
            seen_edges.add(e0)
            while cur not in bset:
                nb = [x for x in adj[cur] if x != prev]
                if len(nb) != 1:
                    raise VerifierError("bad subdivision path")
                prev, cur = cur, nb[0]
                seen_edges.add((min(prev, cur), max(prev, cur)))
            if cur == b:
                raise VerifierError("subdivision path is a loop")
            pairs.append((min(b, cur), max(b, cur)))
    if len(seen_edges) != len(set((min(u, v), max(u, v)) for u, v in edges)):
        raise VerifierError("Kuratowski candidate has extra edges or cycles")
    if len(set(pairs)) != len(pairs):
        raise VerifierError("subdivision has parallel branch paths")
    pset = set(pairs)
    if len(branch) == 5 and all(deg[v] == 4 for v in branch) and len(pairs) == 10 \
            and all((a, b) in pset for i, a in enumerate(branch) for b in branch[i + 1:]):
        return "K5", branch
    if len(branch) == 6 and all(deg[v] == 3 for v in branch) and len(pairs) == 9:
        side_b = sorted(set(x for p in pairs for x in p if branch[0] in p) - {branch[0]})
        side_a = sorted(set(branch) - set(side_b))
        if len(side_a) == 3 and len(side_b) == 3 and \
                all((min(a, b), max(a, b)) in pset for a in side_a for b in side_b):
            return "K3,3", side_a + side_b
    raise VerifierError("candidate is not a subdivision of K5 or K3,3")


def planarity(n, adj):
    rotation = dmp_planar_rotation(n, adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    if rotation is not None:
        nf, nc = check_rotation_system(n, adj, rotation)
        return True, {"type": "embedding",
                      "check": "rotation system; V-E+F=2 in each of %d components" % nc,
                      "faces": nf,
                      "rotation": [rotation[v] for v in range(n)]}
    sub = kuratowski_subgraph(n, edges)
    kind, branch = check_kuratowski(n, sub)
    return False, {"type": "kuratowski", "kind": kind, "branch_vertices": branch,
                   "edges": [list(e) for e in sub]}


# ---------------------------------------------------------------------------
# Strong components (Tarjan, iterative) -- used by the DP only
# ---------------------------------------------------------------------------

def tarjan_scc(n, out):
    index = [-1] * n
    low = [0] * n
    onstack = [False] * n
    st = []
    comps = []
    counter = 0
    for s in range(n):
        if index[s] != -1:
            continue
        work = [(s, iter(sorted(out[s])))]
        index[s] = low[s] = counter
        counter += 1
        st.append(s)
        onstack[s] = True
        while work:
            v, it = work[-1]
            pushed = False
            for w in it:
                if index[w] == -1:
                    index[w] = low[w] = counter
                    counter += 1
                    st.append(w)
                    onstack[w] = True
                    work.append((w, iter(sorted(out[w]))))
                    pushed = True
                    break
                elif onstack[w] and index[w] < low[v]:
                    low[v] = index[w]
            if pushed:
                continue
            work.pop()
            if work:
                u = work[-1][0]
                if low[v] < low[u]:
                    low[u] = low[v]
            if low[v] == index[v]:
                c = []
                while True:
                    x = st.pop()
                    onstack[x] = False
                    c.append(x)
                    if x == v:
                        break
                comps.append(sorted(c))
    return comps


# ---------------------------------------------------------------------------
# Algorithm 1: DP over a nice tree decomposition (reachability states)
# ---------------------------------------------------------------------------

def elimination_order(n, adj, prio=None):
    if prio is None:
        prio = [0] * n
    g = [set(a) for a in adj]
    alive = set(range(n))
    order = []
    bags = {}
    while alive:
        best = None
        for v in sorted(alive):
            nb = sorted(g[v])
            fill = 0
            for i in range(len(nb)):
                gi = g[nb[i]]
                for j in range(i + 1, len(nb)):
                    if nb[j] not in gi:
                        fill += 1
            key = (fill, len(nb), prio[v], v)
            if best is None or key < best:
                best = key
        v = best[3]
        nb = sorted(g[v])
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                g[nb[i]].add(nb[j])
                g[nb[j]].add(nb[i])
        for a in nb:
            g[a].discard(v)
        alive.remove(v)
        order.append(v)
        bags[v] = frozenset(nb) | {v}
    return order, bags


TD_TRIES = 24


def tree_decomposition(n, adj):
    """Min-fill elimination (best of several seeded tie-breaks), turned into
    a rooted decomposition and validated (edge coverage, connectivity)."""
    import random
    rng = random.Random(20261205)
    best = None
    for t in range(TD_TRIES + 1):
        prio = None if t == 0 else [rng.random() for _ in range(n)]
        order, bags = elimination_order(n, adj, prio)
        cost = (max((len(b) for b in bags.values()), default=0),
                sum(1 << len(b) for b in bags.values()))
        if best is None or cost < best[0]:
            best = (cost, order, bags)
    _, order, bags = best
    pos = {v: i for i, v in enumerate(order)}
    parent = {}
    for v in order:
        rest = bags[v] - {v}
        parent[v] = min(rest, key=lambda x: pos[x]) if rest else "R"
    bags = dict(bags)
    bags["R"] = frozenset()
    nodes = order + ["R"]
    for u in range(n):
        for v in adj[u]:
            if u < v and not any(u in bags[t] and v in bags[t] for t in nodes):
                raise VerifierError("tree decomposition misses edge %d-%d" % (u, v))
    for x in range(n):
        cnt = sum(1 for t in nodes if x in bags[t])
        links = sum(1 for t in order if x in bags[t] and x in bags[parent[t]])
        if cnt == 0 or links != cnt - 1:
            raise VerifierError("bags of vertex %d are not connected" % x)
    width = max(len(bags[t]) for t in nodes) - 1
    return bags, parent, nodes, width


def nice_decomposition(n, adj, bags, parent, nodes):
    """Nodes children-first: ('leaf',()), ('intro',bag,[c],v),
    ('forget',bag,[c],v), ('edge',bag,[c],(u,v)), ('join',bag,[c1,c2]).
    Every edge is introduced exactly once, just before the first of its
    endpoints is forgotten (both endpoints are then in the bag)."""
    nice = []
    introduced = set()
    children = {t: [] for t in nodes}
    for t in nodes:
        if t != "R":
            children[parent[t]].append(t)
    top = {}

    def add(node):
        nice.append(node)
        return len(nice) - 1

    def forget(cur, curbag, x):
        for y in sorted(curbag):
            if y != x and y in adj[x]:
                e = (min(x, y), max(x, y))
                if e not in introduced:
                    introduced.add(e)
                    cur = add(("edge", tuple(sorted(curbag)), [cur], e))
        curbag = curbag - {x}
        cur = add(("forget", tuple(sorted(curbag)), [cur], x))
        return cur, curbag

    for t in nodes:
        target = bags[t]
        branches = []
        for c in children[t]:
            cur, curbag = top[c], set(bags[c])
            for x in sorted(curbag - target):
                cur, curbag = forget(cur, curbag, x)
            for x in sorted(target - curbag):
                curbag = curbag | {x}
                cur = add(("intro", tuple(sorted(curbag)), [cur], x))
            branches.append(cur)
        if not branches:
            cur = add(("leaf", ()))
            curbag = set()
            for x in sorted(target):
                curbag = curbag | {x}
                cur = add(("intro", tuple(sorted(curbag)), [cur], x))
            branches.append(cur)
        cur = branches[0]
        for b in branches[1:]:
            cur = add(("join", tuple(sorted(target)), [cur, b]))
        top[t] = cur
    root = top["R"]
    m = sum(len(a) for a in adj) // 2
    if len(introduced) != m:
        raise VerifierError("nice decomposition introduced %d of %d edges" % (len(introduced), m))
    if nice[root][1] != ():
        raise VerifierError("root bag not empty")
    return nice, root


DP_PRUNE = True


def _prune_dominated(T, k):
    """Drop a state B when a state A has the same in-pattern, a pointwise
    smaller-or-equal reachability relation and a value >= B's: every
    completion that is acyclic for B is acyclic for A (cycle creation is
    monotone in the relation), with the same added weight."""
    groups = {}
    for s, (val, back) in T.items():
        pat = tuple(r >= 0 for r in s)
        packed = 0
        for r in s:
            packed = (packed << k) | (r if r >= 0 else 0)  # r < 2^k
        groups.setdefault(pat, []).append((val, packed, s))
    out = {}
    for lst in groups.values():
        lst.sort(key=lambda t: (-t[0], bin(t[1]).count("1")))
        kept = []
        for val, packed, s in lst:
            for kp in kept:
                if kp & ~packed == 0:
                    break
            else:
                kept.append(packed)
                out[s] = T[s]
    return out


def dp_component(k, arcs, W):
    """Max weight acyclic set of a digraph on 0..k-1 (arcs list, W ints).

    State at a nice node with sorted bag B: tuple aligned with B; entry -1
    if the vertex is not in S, else the bitmask (bit = vertex id) of the bag
    vertices it reaches by a nonempty directed path in the partial digraph
    (S-vertices of the subtree, arcs introduced in the subtree).  The partial
    digraph is acyclic.  Value: max weight of S within the subtree."""
    adj = [set() for _ in range(k)]
    arcdir = {}
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
        arcdir[(min(u, v), max(u, v))] = (u, v)
    bags, parent, nodes, width = tree_decomposition(k, adj)
    nice, root = nice_decomposition(k, adj, bags, parent, nodes)
    tables = [None] * len(nice)
    for idx, node in enumerate(nice):
        kind = node[0]
        if kind == "leaf":
            tables[idx] = {(): (0, None)}
            continue
        bag = node[1]
        if kind == "intro":
            c = node[2][0]
            v = node[3]
            p = bag.index(v)
            T = {}
            wv = W[v]
            for s, (val, _) in tables[c].items():
                T[s[:p] + (-1,) + s[p:]] = (val, s)
                T[s[:p] + (0,) + s[p:]] = (val + wv, s)
            tables[idx] = T
        elif kind == "forget":
            c = node[2][0]
            x = node[3]
            p = nice[c][1].index(x)
            clear = ~(1 << x)
            T = {}
            for s, (val, _) in tables[c].items():
                t = tuple(r & clear if r >= 0 else -1 for r in s[:p] + s[p + 1:])
                old = T.get(t)
                if old is None or val > old[0]:
                    T[t] = (val, s)
            tables[idx] = _prune_dominated(T, k) if DP_PRUNE else T
        elif kind == "edge":
            c = node[2][0]
            u, v = arcdir[node[3]]
            iu, iv = bag.index(u), bag.index(v)
            T = {}
            for s, (val, _) in tables[c].items():
                su, sv = s[iu], s[iv]
                if su >= 0 and sv >= 0:
                    if (sv >> u) & 1:
                        continue  # v already reaches u: the arc closes a cycle
                    add = (1 << v) | sv
                    t = tuple(r | add if (r >= 0 and (i == iu or (r >> u) & 1)) else r
                              for i, r in enumerate(s))
                else:
                    t = s
                old = T.get(t)
                if old is None or val > old[0]:
                    T[t] = (val, s)
            tables[idx] = T
        elif kind == "join":
            c1, c2 = node[2]
            kb = len(bag)
            groups = {}
            for s2, (val2, _) in tables[c2].items():
                pat = tuple(r >= 0 for r in s2)
                groups.setdefault(pat, []).append((s2, val2))
            T = {}
            for s1, (val1, _) in tables[c1].items():
                pat = tuple(r >= 0 for r in s1)
                g = groups.get(pat)
                if not g:
                    continue
                P = [i for i in range(kb) if pat[i]]
                wS = sum(W[bag[i]] for i in P)
                for s2, val2 in g:
                    R = list(s1)
                    for i in P:
                        R[i] |= s2[i]
                    # Warshall closure on the in-bag vertices (paths of the
                    # union alternate between the two sides at bag vertices)
                    for j in P:
                        bj = 1 << bag[j]
                        Rj = R[j]
                        for i in P:
                            if R[i] & bj:
                                R[i] |= Rj
                    ok = True
                    for i in P:
                        if (R[i] >> bag[i]) & 1:
                            ok = False
                            break
                    if not ok:
                        continue
                    t = tuple(R)
                    val = val1 + val2 - wS
                    old = T.get(t)
                    if old is None or val > old[0]:
                        T[t] = (val, (s1, s2))
            tables[idx] = _prune_dominated(T, k) if DP_PRUNE else T
        else:
            raise VerifierError("unknown nice node %r" % kind)
    rt = tables[root]
    if () not in rt:
        raise VerifierError("DP root table empty")
    best = rt[()][0]
    member = {}
    stack = [(root, ())]
    while stack:
        idx, s = stack.pop()
        node = nice[idx]
        kind = node[0]
        if kind == "leaf":
            continue
        back = tables[idx][s][1]
        if kind == "intro":
            inside = s[node[1].index(node[3])] >= 0
            if member.setdefault(node[3], inside) != inside:
                raise VerifierError("inconsistent membership of %d" % node[3])
            stack.append((node[2][0], back))
        elif kind in ("forget", "edge"):
            stack.append((node[2][0], back))
        else:
            stack.append((node[2][0], back[0]))
            stack.append((node[2][1], back[1]))
    if sorted(member) != list(range(k)):
        raise VerifierError("DP reconstruction did not reach every vertex")
    S = sorted(v for v, inside in member.items() if inside)
    return best, S, {"width": width, "nice_nodes": len(nice),
                     "max_states": max(len(t) for t in tables)}


def dp_widths(n, out):
    """Decomposition width of each nontrivial strong component."""
    res = []
    for comp, sub_arcs in _scc_subproblems(n, out):
        k = len(comp)
        adj = [set() for _ in range(k)]
        for u, v in sub_arcs:
            adj[u].add(v)
            adj[v].add(u)
        res.append(tree_decomposition(k, adj)[3])
    return res


def _scc_subproblems(n, out):
    for comp in tarjan_scc(n, out):
        if len(comp) < 2:
            continue
        loc = {v: i for i, v in enumerate(comp)}
        sub_arcs = [(loc[u], loc[v]) for u in comp for v in out[u] if v in loc]
        yield comp, sub_arcs


def max_acyclic_dp(n, out, W):
    """M by the DP: every cycle lies in one strong component, so S is acyclic
    iff S meets each component in an acyclic set.  Vertices of trivial
    components are always taken."""
    in_scc = set()
    total = 0
    S = []
    stats = {"components": 0, "width": -1, "max_states": 0}
    for comp, sub_arcs in _scc_subproblems(n, out):
        in_scc.update(comp)
        best, Sl, st = dp_component(len(comp), sub_arcs, [W[v] for v in comp])
        total += best
        S.extend(comp[i] for i in Sl)
        stats["components"] += 1
        stats["width"] = max(stats["width"], st["width"])
        stats["max_states"] = max(stats["max_states"], st["max_states"])
    for v in range(n):
        if v not in in_scc:
            total += W[v]
            S.append(v)
    return total, sorted(S), stats


# ---------------------------------------------------------------------------
# Algorithm 2: branch and bound on bitmasks
# ---------------------------------------------------------------------------

class BranchAndBound:
    """Exact max weight acyclic set.

    A subproblem is (alive, inm, rch): alive = vertices still allowed,
    inm subset of alive = vertices fixed in S, rch[a] (a in inm) = bitmask of
    inm-vertices reachable from a by a nonempty path in D[inm].
    solve() returns (val, mask) with val = max w(S - inm) over acyclic S,
    inm <= S <= alive, when that maximum exceeds `floor`; otherwise
    (floor, None).

    Reductions (each preserves the optimum):
      * an undecided u with W[u] = 0, or with a path in D[inm] from an
        out-neighbour of u to an in-neighbour of u, is removed;
      * an undecided u lying on no cycle of D[alive] is put in S (adding
        it to any acyclic subset of alive keeps it acyclic);
      * D[alive] splits into strong components that are solved separately.
    Upper bound per component C: w(undecided in C) minus a greedy weighted
    cycle packing in D[C] (sum of y_Z over cycles Z, with each undecided
    vertex v loaded at most W[v]); by LP duality every completion deletes at
    least that much weight from C."""

    def __init__(self, n, out, W, node_limit=None):
        self.n = n
        self.W = W
        self.out = [0] * n
        self.inn = [0] * n
        for u in range(n):
            for v in out[u]:
                self.out[u] |= 1 << v
                self.inn[v] |= 1 << u
        self.nodes = 0
        self.limit = node_limit

    def _closure_succ(self, u, inm, rch):
        R = 0
        for s in bits(self.out[u] & inm):
            R |= (1 << s) | rch[s]
        return R

    def _add(self, u, inm, rch):
        R = self._closure_succ(u, inm, rch)
        P = self.inn[u] & inm
        if R & P:
            raise VerifierError("B&B tried to add a vertex closing a cycle")
        bu = 1 << u
        for a in bits(inm):
            if ((1 << a) | rch[a]) & P:
                rch[a] |= bu | R
        rch[u] = R
        return inm | bu

    def _reach(self, v, alive, adjm):
        seen = 1 << v
        frontier = seen
        while frontier:
            nxt = 0
            for x in bits(frontier):
                nxt |= adjm[x]
            nxt &= alive & ~seen
            seen |= nxt
            frontier = nxt
        return seen

    def _sccs(self, alive):
        rem = alive
        comps = []
        while rem:
            v = (rem & -rem).bit_length() - 1
            c = self._reach(v, alive, self.out) & self._reach(v, alive, self.inn)
            comps.append(c)
            rem &= ~c
        return comps

    def _short_cycle(self, s, allowed):
        """A shortest directed cycle through s in D[allowed] (BFS), or None."""
        out = self.out
        par = {s: None}
        seen = 1 << s
        frontier = [s]
        bs = 1 << s
        while frontier:
            for x in frontier:
                if out[x] & bs:
                    cyc = [x]
                    while par[cyc[-1]] is not None:
                        cyc.append(par[cyc[-1]])
                    return cyc
            nxt = []
            for x in frontier:
                m = out[x] & allowed & ~seen
                seen |= m
                for y in bits(m):
                    par[y] = x
                    nxt.append(y)
            frontier = nxt
        return None

    def _packing(self, comp, inm):
        W = self.W
        und = comp & ~inm
        cap = {u: W[u] for u in bits(und)}
        allowed = comp
        lb = 0
        for s in sorted(cap, key=lambda u: (cap[u], u)):
            while cap[s] > 0:
                cyc = self._short_cycle(s, allowed)
                if cyc is None:
                    break
                ucyc = [x for x in cyc if not (inm >> x) & 1]
                if not ucyc:
                    raise VerifierError("cycle inside the included set")
                d = min(cap[x] for x in ucyc)
                lb += d
                for x in ucyc:
                    cap[x] -= d
                    if cap[x] == 0:
                        allowed &= ~(1 << x)
        return lb

    def _greedy(self, comp, inm, rch):
        W = self.W
        rch = list(rch)
        und = sorted(bits(comp & ~inm), key=lambda u: (-W[u], u))
        val = 0
        got = 0
        cur = inm
        for u in und:
            if self._closure_succ(u, cur, rch) & self.inn[u] & cur:
                continue
            cur = self._add(u, cur, rch)
            val += W[u]
            got |= 1 << u
        return val, got

    def solve(self, alive, inm, rch, floor):
        self.nodes += 1
        if self.limit is not None and self.nodes > self.limit:
            raise NodeLimit()
        W = self.W
        rch = list(rch)
        added = 0
        gained = 0
        while True:
            changed = False
            for u in bits(alive & ~inm):
                if W[u] == 0 or (self._closure_succ(u, inm, rch) & self.inn[u] & inm):
                    alive &= ~(1 << u)
                    changed = True
            comps = []
            for c in self._sccs(alive):
                if c & (c - 1) == 0:
                    if c & ~inm:
                        u = c.bit_length() - 1
                        inm = self._add(u, inm, rch)
                        added |= c
                        gained += W[u]
                        changed = True
                else:
                    comps.append(c)
            if not changed:
                break
        if not comps:
            return gained, added
        ubs = []
        for c in comps:
            und = c & ~inm
            ubs.append(sum(W[u] for u in bits(und)) - self._packing(c, inm))
        if gained + sum(ubs) <= floor:
            return floor, None
        if len(comps) > 1:
            acc = gained
            accset = added
            rest = sum(ubs)
            order = sorted(range(len(comps)), key=lambda i: popcount(comps[i]))
            for i in order:
                c = comps[i]
                rest -= ubs[i]
                f = floor - acc - rest
                val, s = self.solve(c, inm & c, rch, f)
                if s is None:
                    return floor, None
                acc += val
                accset |= s
            if acc <= floor:
                return floor, None
            return acc, accset
        c = comps[0]
        inm &= c  # included vertices outside c share no cycle with c
        cfloor = floor - gained
        g, gset = self._greedy(c, inm, rch)
        if g > cfloor:
            bestval, bestset = g, gset
        else:
            bestval, bestset = cfloor, None
        if bestset is not None and bestval >= ubs[0]:
            return gained + bestval, added | bestset
        und = c & ~inm
        out, inn = self.out, self.inn

        def score(u):
            return (popcount(out[u] & c) * popcount(inn[u] & c), W[u], -u)
        v = max(bits(und), key=score)
        bv = 1 << v
        # v in S (allowed: the reductions removed every vertex closing a cycle)
        r1 = list(rch)
        in1 = self._add(v, inm, r1)
        val, s = self.solve(c, in1, r1, bestval - W[v])
        if s is not None and val + W[v] > bestval:
            bestval, bestset = val + W[v], s | bv
        # v not in S
        val, s = self.solve(c & ~bv, inm, rch, bestval)
        if s is not None and val > bestval:
            bestval, bestset = val, s
        if bestset is None:
            return floor, None
        return gained + bestval, added | bestset


def max_acyclic_bb(n, out, W, node_limit=None):
    bb = BranchAndBound(n, out, W, node_limit)
    val, mask = bb.solve((1 << n) - 1, 0, [0] * n, -1)
    if mask is None:
        raise VerifierError("B&B returned no set")
    S = sorted(bits(mask))
    return val, S, {"bb_nodes": bb.nodes}


# ---------------------------------------------------------------------------
# M(y) with both algorithms
# ---------------------------------------------------------------------------

def compute_max_acyclic(n, out, W, method):
    stats = {}
    widths = dp_widths(n, out)
    width = max(widths, default=-1)
    stats["dp_width"] = width
    run_dp = method in ("dp", "both") or (method == "auto" and width <= DP_AUTO_WIDTH)
    run_bb = method in ("bb", "both", "auto")
    LAST_TIMINGS.clear()
    results = []
    if run_dp:
        t0 = time.time()
        best, S, st = max_acyclic_dp(n, out, W)
        LAST_TIMINGS["dp"] = time.time() - t0
        stats["dp_value"] = best
        stats["dp_max_states"] = st["max_states"]
        stats["dp_components"] = st["components"]
        results.append(("dp", best, S))
    if run_bb:
        t0 = time.time()
        best, S, st = max_acyclic_bb(n, out, W)
        LAST_TIMINGS["bb"] = time.time() - t0
        stats["bb_value"] = best
        stats["bb_nodes"] = st["bb_nodes"]
        results.append(("bb", best, S))
    for name, best, S in results:
        if not is_acyclic_set(n, out, S):
            raise VerifierError("%s returned a set that is not acyclic" % name)
        if sum(W[v] for v in S) != best:
            raise VerifierError("%s returned a set whose weight differs from its value" % name)
    vals = set(b for _, b, _ in results)
    if len(vals) != 1:
        raise VerifierError("algorithms disagree: %s"
                            % ", ".join("%s=%d" % (nm, b) for nm, b, _ in results))
    stats["algorithms"] = [nm for nm, _, _ in results]
    return results[0][1], results[0][2], stats


# ---------------------------------------------------------------------------
# LP feasibility (gw): min x-weight directed cycle by Dijkstra on a split graph
# ---------------------------------------------------------------------------

def min_weight_cycle(n, out, X):
    """Exact minimum of x(C) over directed cycles C (x >= 0), with a cycle
    attaining it; None if the digraph is acyclic.

    Split graph: node 2v = v_in, 2v+1 = v_out; arc v_in -> v_out of length
    x_v; arc u_out -> v_in of length 0 for each arc u -> v.  The min x-weight
    cycle through s is x_s + dist(s_out, s_in).  For every source the
    Dijkstra labels are re-checked to be a feasible potential (label(src) = 0
    and label(b) <= label(a) + len(a,b) on every arc), which proves that
    each label is at most the true distance, independently of Dijkstra."""
    if any(x < 0 for x in X):
        raise VerifierError("min_weight_cycle needs x >= 0")
    N = 2 * n
    sarcs = [[] for _ in range(N)]
    for v in range(n):
        sarcs[2 * v].append((2 * v + 1, X[v]))
    for u in range(n):
        for v in out[u]:
            sarcs[2 * u + 1].append((2 * v, Fraction(0)))
    best = None
    best_cycle = None
    for s in range(n):
        src = 2 * s + 1
        dist = {src: Fraction(0)}
        par = {src: None}
        done = set()
        heap = [(Fraction(0), 0, src)]
        cnt = 1
        while heap:
            d, _, a = heapq.heappop(heap)
            if a in done:
                continue
            done.add(a)
            for b, ln in sarcs[a]:
                nd = d + ln
                if b not in dist or nd < dist[b]:
                    dist[b] = nd
                    par[b] = a
                    heapq.heappush(heap, (nd, cnt, b))
                    cnt += 1
        # dual check of the labels
        if dist[src] != 0:
            raise VerifierError("Dijkstra source label not 0")
        for a in range(N):
            if a not in dist:
                continue
            for b, ln in sarcs[a]:
                if b not in dist or dist[b] > dist[a] + ln:
                    raise VerifierError("Dijkstra labels are not a feasible potential")
        t = 2 * s
        if t in dist:
            val = dist[t] + X[s]
            if best is None or val < best:
                # recover the cycle: vertices whose v_in lies on the path
                path = [t]
                while par[path[-1]] is not None:
                    path.append(par[path[-1]])
                path.reverse()  # src ... t
                cyc = [s] + [p // 2 for p in path[1:] if p % 2 == 0 and p != t]
                best, best_cycle = val, cyc
    if best_cycle is not None:
        L = len(best_cycle)
        if len(set(best_cycle)) != L or L < 2:
            raise VerifierError("min cycle certificate is not a simple cycle")
        for i in range(L):
            if best_cycle[(i + 1) % L] not in out[best_cycle[i]]:
                raise VerifierError("min cycle certificate uses a non-arc")
        if sum(X[v] for v in best_cycle) != best:
            raise VerifierError("min cycle certificate weight mismatch")
    return best, best_cycle


# ---------------------------------------------------------------------------
# Verdict
# ---------------------------------------------------------------------------

def verify_bytes(raw, test_threshold=None, method="auto"):
    v = {"status": None, "claim": None, "n": None, "m": None,
         "simple": None, "planar": None, "digirth": None,
         "total": None, "max_acyclic": None, "max_acyclic_set": None,
         "witness_sha256": hashlib.sha256(raw).hexdigest(),
         "reasons": [], "certificates": {}}
    if test_threshold is not None:
        v["TEST_THRESHOLD_NOT_SPEC"] = True
    try:
        try:
            claim, n, A, g, Y, X = parse_witness(raw)
        except InvalidWitness as e:
            v["status"] = "INVALID"
            v["reasons"].append("parse: %s" % e)
            return v
        v["claim"] = claim
        if claim == CLAIM_HS:
            v.update({"g": g, "ratio": None, "threshold": None})
            threshold = Fraction(g - 1, g - 2)
        else:
            v.update({"tau_lower": None, "lp_value": None, "lp_feasible": None,
                      "gap": None, "threshold": None, "min_cycle_x": None})
            threshold = GW_THRESHOLD
        if test_threshold is not None:
            threshold = test_threshold
        v["threshold"] = frac_str(threshold)
        v["n"] = n
        v["m"] = len(A)
        simple, why, out, und = check_simple(n, A)
        v["simple"] = simple
        if not simple:
            v["status"] = "INVALID"
            v["reasons"].append("not simple: %s" % why)
            return v
        if all(y == 0 for y in Y):
            v["status"] = "INVALID"
            v["reasons"].append("all weights are zero")
            return v
        planar, pcert = planarity(n, und)
        v["planar"] = planar
        v["certificates"]["planarity"] = pcert
        if not planar:
            v["reasons"].append("not planar: contains a subdivision of %s" % pcert["kind"])
        dg, dcyc = digirth(n, out)
        v["digirth"] = dg if dg is not None else "inf"
        if dcyc is not None:
            v["certificates"]["shortest_cycle"] = dcyc
        L, W = scale_weights(Y)
        best, S, stats = compute_max_acyclic(n, out, W, method)
        total = sum(W)
        v["total"] = frac_str(Fraction(total, L))
        v["max_acyclic"] = frac_str(Fraction(best, L))
        v["max_acyclic_set"] = S
        v["certificates"]["max_acyclic"] = stats
        v["certificates"]["scale"] = str(L)
        hyp_ok = planar
        if claim == CLAIM_HS:
            ratio = Fraction(total, best)
            v["ratio"] = frac_str(ratio)
            if dg is not None and dg < g:
                hyp_ok = False
                v["reasons"].append("digirth %d < g = %d" % (dg, g))
            would = ratio > threshold
        else:
            tau = Fraction(total - best, L)
            v["tau_lower"] = frac_str(tau)
            lp_value = sum(Fraction(w) * x for w, x in zip(Y, X))
            v["lp_value"] = frac_str(lp_value)
            if any(x < 0 for x in X):
                feasible = False
                v["reasons"].append("lp_point has a negative entry")
            else:
                mc, mcyc = min_weight_cycle(n, out, X)
                if mc is None:
                    feasible = True
                else:
                    v["min_cycle_x"] = frac_str(mc)
                    v["certificates"]["min_cycle"] = mcyc
                    feasible = mc >= 1
                    if not feasible:
                        v["reasons"].append("cycle %s has x-weight %s < 1" % (mcyc, frac_str(mc)))
            v["lp_feasible"] = feasible
            if not feasible:
                hyp_ok = False
            if lp_value != 0:
                gap = tau / lp_value
                v["gap"] = frac_str(gap)
                would = gap > threshold
            else:
                if feasible and tau != 0:
                    raise VerifierError("feasible x of value 0 but tau > 0")
                v["reasons"].append("lp_value is 0: gap undefined")
                would = False
        if hyp_ok and would and stats["algorithms"] != ["dp", "bb"]:
            best2, S2, stats2 = compute_max_acyclic(n, out, W, "both")
            if best2 != best:
                raise VerifierError("re-check with both algorithms changed M")
            stats2["note"] = "violation re-checked by DP and B&B"
            v["certificates"]["max_acyclic"] = stats2
        if not hyp_ok:
            v["status"] = "INVALID"
        elif would:
            v["status"] = "VIOLATED"
        else:
            v["status"] = "NOT_VIOLATED"
        return v
    except Exception as e:  # an internal failure is an ERROR, never a verdict
        v["status"] = "ERROR"
        v["reasons"].append("%s: %s" % (type(e).__name__, e))
        return v


def main(argv):
    args = argv[1:]
    method = "auto"
    test_threshold = None
    verbose = False
    paths = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--method" and i + 1 < len(args):
            method = args[i + 1]
            i += 2
            if method not in ("auto", "dp", "bb", "both"):
                print("bad --method", file=sys.stderr)
                return 2
            continue
        if a == "--test-threshold" and i + 1 < len(args):
            test_threshold = parse_rational(args[i + 1], what="threshold")
            i += 2
            continue
        if a == "--verbose":
            verbose = True
            i += 1
            continue
        paths.append(a)
        i += 1
    if len(paths) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    with open(paths[0], "rb") as fh:
        raw = fh.read()
    v = verify_bytes(raw, test_threshold=test_threshold, method=method)
    if not verbose:
        pc = v["certificates"].get("planarity")
        if pc and pc.get("type") == "embedding":
            pc = dict(pc)
            pc.pop("rotation", None)
            v["certificates"]["planarity"] = pc
    print(json.dumps(v))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
