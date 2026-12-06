"""Independent cylindrical-grid fixtures and topological-order frontier oracle."""
import random
from fractions import Fraction


def cylinder(n, g, seed=103):
    levels = n // 4
    tour = [4*r+c for c in range(4) for r in
            (range(levels) if c%2==0 else reversed(range(levels)))]
    arcs = list(zip(tour, tour[1:]+tour[:1]))
    edges = [(4*r+c, 4*r+(c+1)%4) for r in range(levels) for c in range(4)]
    edges += [(v,v+4) for v in range(n-4)]
    used = {frozenset(a) for a in arcs}
    rng = random.Random(seed+n)
    rng.shuffle(edges)
    out = [set() for _ in range(n)]
    for u,v in arcs:
        out[u].add(v)
    for u,v in edges:
        if {u,v} in used:
            continue
        if rng.randrange(2):
            u,v = v,u
        for a,b in [(u,v),(v,u)]:
            reachable = {b}
            for _ in range(g-2):
                reachable |= {k for j in reachable for k in out[j]}
            if a not in reachable:
                out[a].add(b)
                arcs.append((a,b))
                break
    if n==56:
        arcs = arcs[:104]  # Retains the Hamiltonian cycle.
    return arcs


def frontier(n, arcs, weights):
    # A state records the retained boundary vertices in one possible total
    # topological order. Inserting a vertex anywhere consistent with its
    # earlier neighbors extends a compatible order of the entire prefix.
    neighbors = [set() for _ in range(n)]
    edges = set(map(tuple,arcs))
    for u,v in arcs:
        neighbors[u].add(v)
        neighbors[v].add(u)
    dp = {(): 0}
    for v in range(n):
        nxt = {}
        for boundary, score in dp.items():
            def record(order, value):
                live = tuple(u for u in order if any(a>v for a in neighbors[u]))
                if live not in nxt or nxt[live]<value:
                    nxt[live] = value
            record(boundary, score)
            for i in range(len(boundary)+1):
                if (all((v,u) not in edges for u in boundary[:i])
                    and all((u,v) not in edges for u in boundary[i:])):
                    record(boundary[:i]+(v,)+boundary[i:],score+weights[v])
        dp = nxt
    return dp[()]


def hard_cases():
    for n,g in [(20,6),(40,4),(56,6),(80,6)]:
        arcs = cylinder(n,g,52 if n==56 else 103)
        weights = ([Fraction(1+(v*11)%7,3) for v in range(n)] if n in (20,40)
                   else [1]*n)
        yield n,g,arcs,weights
