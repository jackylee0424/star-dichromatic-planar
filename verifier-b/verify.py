"""Exact verifier for the frozen directed-FVS witness format."""
import json
import re
import sys
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush


def components(vertices, adj):
    left = set(vertices)
    while left:
        stack = [left.pop()]
        group = set(stack)
        while stack:
            new = adj[stack.pop()] & left
            group.update(new)
            stack.extend(new)
            left.difference_update(new)
        yield group


def embedding(vertices, edges):
    """Extend a connected plane drawing by ears, trying every facial corner."""
    if not edges:
        return [list(vertices)]
    uv = min(edges)
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def extend(drawn, remaining, faces):
        if not remaining:
            return faces
        ears = [[u, v] for u, v in remaining if u in drawn and v in drawn]
        for group in components(vertices - drawn, adj):
            attachments = sorted({v for u in group for v in adj[u] & drawn})
            if not any(set(attachments) <= set(f) for f in faces):
                return None
            start = attachments[0]
            first = min(adj[start] & group)
            path = [start, first]
            if len(attachments) > 1:
                end = attachments[1]
                prev = {first: start}
                q = deque([first])
                while q:
                    u = q.popleft()
                    if end in adj[u]:
                        break
                    for v in (adj[u] & group) - prev.keys():
                        prev[v] = u
                        q.append(v)
                path = [end, u]
                while path[-1] != start:
                    path.append(prev[path[-1]])
                path.reverse()
            ears.append(path)

        def placements(path):
            a, b = path[0], path[-1]
            return [(k, i, j) for k, f in enumerate(faces)
                    for i, u in enumerate(f) if u == a
                    for j in ([-1] if b not in drawn else
                              [t for t, v in enumerate(f) if v == b])]

        slots, path = min(((placements(p), p) for p in ears),
                          key=lambda pair: len(pair[0]))
        rest = remaining - {tuple(sorted(e)) for e in zip(path, path[1:])}
        for k, i, j in slots:
            f = faces[k][i:] + faces[k][:i]
            if j == -1:
                added = [path + f]
            else:
                t = (j - i) % len(f)
                added = [path[:-1] + f[t:], path[:0:-1] + f[:t]]
            result = extend(drawn.union(path), rest, faces[:k] + faces[k+1:] + added)
            if result is not None:
                return result
        return None

    return extend(set(uv), edges - {uv}, [list(uv)])


def planar_certificate(n, arcs):
    edges = {tuple(sorted(e)) for e in arcs}
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    drawings = []
    for vs in components(range(n), adj):
        es = {e for e in edges if e[0] in vs}
        faces = embedding(vs, es)
        if faces is None:
            # Edge-minimal nonplanar graphs are Kuratowski subdivisions
            # apart from isolated vertices. Test each edge for deletion.
            core = es.copy()
            for edge in sorted(es):
                trial = core - {edge}
                groups = {v: set() for v in vs}
                for u, v in trial:
                    groups[u].add(v)
                    groups[v].add(u)
                if any(embedding(g, {e for e in trial if e[0] in g}) is None
                       for g in components(vs, groups)):
                    core = trial
            check_kuratowski(core)
            return False, {"kuratowski_edges": sorted(core)}
        assert len(vs) - len(es) + len(faces) == 2
        if es:
            darts = [(u, f[(i+1) % len(f)]) for f in faces for i, u in enumerate(f)]
            assert sorted(darts) == sorted(list(es) + [(v,u) for u,v in es])
            # The cyclic successor permutation at each vertex must be one orbit.
            rotation = {v: {} for v in vs}
            for f in faces:
                for i, v in enumerate(f):
                    rotation[v][f[i-1]] = f[(i+1) % len(f)]
            for v, perm in rotation.items():
                u = next(iter(perm))
                seen = set()
                while u not in seen:
                    seen.add(u)
                    u = perm[u]
                assert seen == adj[v]
        drawings.append(faces)
    return True, {"component_faces": drawings}


def check_kuratowski(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    for u in list(adj):
        if len(adj[u]) == 2:
            a, b = adj.pop(u)
            assert b not in adj[a]
            adj[a].remove(u)
            adj[b].remove(u)
            adj[a].add(b)
            adj[b].add(a)
    if len(adj) == 5:
        assert all(len(s) == 4 for s in adj.values())
    else:
        side = next(iter(adj.values()))
        assert len(adj) == 6 and len(side) == 3
        assert all(s == (adj.keys()-side if u in side else side) for u,s in adj.items())


def girth(adj):
    best = None
    for s in range(len(adj)):
        d = {s: 0}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v == s:
                    length = d[u]+1
                    best = length if best is None else min(best, length)
                elif v not in d:
                    d[v] = d[u]+1
                    q.append(v)
    return best


def minimum_cycle(adj, x):
    best = None
    for s in range(len(adj)):
        dist = {s: 0}
        heap = [(0, s)]
        while heap:
            cost, u = heappop(heap)
            if dist[u] != cost:
                continue
            alt = cost + x[u]
            for v in adj[u]:
                if v == s:
                    best = alt if best is None else min(best, alt)
                elif v not in dist or alt < dist[v]:
                    dist[v] = alt
                    heappush(heap, (alt, v))
    return best


def minimum_cover(constraints, weights):
    """Exact minimum-weight hitting set on a finite collection of cycles."""
    from math import lcm
    scale = lcm(*(w.denominator for w in weights))
    cost = [int(w * scale) for w in weights]
    rows = sorted(constraints, key=lambda c: (len(c), sorted(c)))
    covers = [0] * len(cost)
    for i, row in enumerate(rows):
        for v in row:
            covers[v] |= 1 << i

    # Disjoint cycle families have additive minima, even if an as-yet
    # undiscovered cycle later connects them in the outer separation loop.
    remaining = (1 << len(rows)) - 1
    groups = []
    while remaining:
        pending = remaining & -remaining
        group = []
        while pending:
            bit = pending & -pending
            pending ^= bit
            remaining ^= bit
            row = rows[bit.bit_length() - 1]
            group.append(row)
            for v in row:
                pending |= covers[v] & remaining
        groups.append(group)
    if len(groups) > 1:
        return set().union(*(minimum_cover(group, weights) for group in groups))

    # A no-more-expensive vertex covering a superset can replace v.
    # Break equal-column ties by index to retain a representative.
    usable = [v for v, col in enumerate(covers) if col and not any(
        u != v and col & ~other == 0 and cost[u] <= cost[v]
        and (col != other or (cost[u], u) < (cost[v], v))
        for u, other in enumerate(covers))]
    allowed = set(usable)
    options = [sorted(row & allowed) for row in rows]
    row_order = sorted(range(len(rows)), key=lambda i: len(options[i]))
    pending = (1 << len(rows)) - 1
    best = set()
    while pending:
        v = min((v for v in usable if covers[v] & pending),
                key=lambda v: Fraction(cost[v], (covers[v] & pending).bit_count()))
        best.add(v)
        pending &= ~covers[v]
    upper = sum(cost[v] for v in best)
    seen = {}

    def branch(mask, spent, selected):
        nonlocal upper, best
        if spent >= upper:
            return
        if not mask:
            upper, best = spent, set(selected)
            return
        if mask in seen and seen[mask] <= spent:
            return
        if len(seen) >= 100000:
            seen.clear()
        seen[mask] = spent

        # Raise a dual cycle price until some allowed vertex saturates.
        # All accumulated prices are feasible for the reduced cover problem.
        capacity = cost.copy()
        bound = spent
        pivot = None
        for i in row_order:
            if not mask & (1 << i):
                continue
            if pivot is None:
                pivot = i
            price = min(capacity[v] for v in options[i])
            if price:
                bound += price
                if bound >= upper:
                    return
                for v in options[i]:
                    capacity[v] -= price
        choices = sorted(options[pivot], key=lambda v:
                         Fraction(cost[v], (covers[v] & mask).bit_count()))
        for v in choices:
            selected.append(v)
            branch(mask & ~covers[v], spent + cost[v], selected)
            selected.pop()

    branch((1 << len(rows)) - 1, 0, [])
    return best


def maximum(adj, w):
    """Solve a growing relaxation containing only known cycle constraints."""
    n = len(adj)
    rev = [set() for _ in adj]
    for u, ns in enumerate(adj):
        for v in ns:
            rev[v].add(u)

    def cycles(active):
        # One shortest return path per closing arc. An empty family proves
        # acyclicity; incomplete cycle coverage suffices for the relaxation.
        found = set()
        for start in active:
            parent = {start: None}
            queue = deque([start])
            while queue:
                u = queue.popleft()
                for v in (adj[u] & active) - parent.keys():
                    parent[v] = u
                    queue.append(v)
            for u in rev[start] & parent.keys():
                path = {start}
                while u != start:
                    path.add(u)
                    u = parent[u]
                found.add(frozenset(path))
        return found

    vertices = set(range(n))
    constraints = cycles(vertices)
    while constraints:
        deleted = minimum_cover(constraints, w)
        chosen = vertices - deleted
        new = cycles(chosen)
        if not new:
            break
        constraints.update(new)
    else:
        chosen = vertices
    # Independent topological deletion check.
    left = set(chosen)
    while left:
        sources = {v for v in left if not rev[v] & left}
        assert sources
        left -= sources
    return sorted(chosen)


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def vector(obj, key, n):
    vals = obj.get(key)
    require(isinstance(vals,list) and len(vals)==n, key)
    require(all(isinstance(v,str) and re.fullmatch(r'[+-]?[0-9]+(?:/[0-9]+)?', v)
                for v in vals), key)
    return list(map(Fraction, vals))


def verify(obj):
    r = dict.fromkeys(('n','m','simple','planar','digirth','total','max_acyclic','max_set'))
    r['status'] = 'INVALID'
    try:
        require(isinstance(obj,dict), 'object required')
        claim = obj.get('claim')
        hs = claim == 'hs-violation'
        require(hs or claim=='gw-dfvs-violation', 'claim')
        r.update(dict.fromkeys(('ratio','threshold') if hs else
                               ('tau_lower','lp_value','lp_feasible','gap')))
        n = obj.get('n')
        require(type(n) is int and n>0, 'n')
        r['n'] = n
        arcs = obj.get('arcs')
        require(isinstance(arcs,list), 'arcs')
        r['m'] = len(arcs)
        require(all(isinstance(e,list) and len(e)==2 and
                    all(type(v) is int and 0<=v<n for v in e) for e in arcs), 'endpoints')
        r['simple'] = (all(u!=v for u,v in arcs) and
                       len({tuple(sorted(e)) for e in arcs})==len(arcs))
        require(r['simple'], 'not simple')
        adj = [set() for _ in range(n)]
        for u,v in arcs:
            adj[u].add(v)
        d = girth(adj)
        r['digirth'] = 'inf' if d is None else d
        r['planar'],r['planarity_certificate'] = planar_certificate(n,arcs)
        require(r['planar'], 'nonplanar')
        w = vector(obj,'weights',n)
        require(min(w)>=0 and any(w), 'weights')
        if hs:
            g = obj.get('g')
            require(type(g) is int and g>=3, 'g')
        else:
            require(all(v.denominator==1 for v in w), 'integer GW weights required')
            x = vector(obj,'lp_point',n)
        s = maximum(adj,w)
        total = sum(w)
        m = sum(w[v] for v in s)
        r.update(total=str(total), max_acyclic=str(m), max_set=s)
        if hs:
            threshold = Fraction(g-1,g-2)
            r.update(ratio=str(total/m),threshold=str(threshold))
            require(d is None or d>=g, 'digirth below g')
            hit = total/m > threshold
        else:
            lp = sum(a*b for a,b in zip(w,x))
            cycle = minimum_cycle(adj,x) if min(x)>=0 else None
            feasible = min(x)>=0 and (cycle is None or cycle>=1)
            tau = total-m
            r.update(tau_lower=str(tau),lp_value=str(lp),lp_feasible=feasible,
                     gap=str(tau/lp) if lp else None)
            require(feasible, 'infeasible LP point')
            hit = 2*tau > 3*lp
        r['status'] = 'VIOLATED' if hit else 'NOT_VIOLATED'
    except (ValueError, ZeroDivisionError) as exc:
        r['reason'] = str(exc)
    return r


if __name__ == '__main__':
    try:
        with open(sys.argv[1], encoding='utf8') as handle:
            result = verify(json.load(handle))
    except (ValueError, UnicodeError) as exc:
        result = dict(status='INVALID', reason=str(exc))
    except Exception as exc:
        result = dict(status='ERROR', reason=repr(exc))
    print(json.dumps(result))
