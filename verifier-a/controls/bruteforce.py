"""Independent brute force for small witnesses (n <= 20).  Shares no code
with verify.py.

Over all 2^n vertex subsets S, acyc[S] is computed by the recursion
  S is acyclic  iff  S is empty, or S has a source v (no in-neighbour in S)
                     and S - v is acyclic
(removing a source neither creates nor destroys cycles).  Then
  M(y)     = max y(S) over acyclic S,
  digirth  = min |S| over non-acyclic S (a shortest cycle's vertex set is
             non-acyclic; a non-acyclic S contains a cycle of length <= |S|),
  min x(C) = min x(S) over non-acyclic S, for x >= 0 (same argument).
Planarity is not computed here: callers pass it (known by construction or a
closed form).
"""

import json
import sys
from fractions import Fraction


def analyse(witness, planar):
    n = witness["n"]
    if n > 20:
        raise ValueError("brute force limited to n <= 20")
    arcs = [tuple(a) for a in witness["arcs"]]
    pairs = set()
    simple = True
    for u, v in arcs:
        if u == v or (u, v) in pairs or (v, u) in pairs:
            simple = False
        pairs.add((u, v))
    res = {"claim": witness["claim"], "n": n, "m": len(arcs), "simple": simple}
    if not simple:
        res["status"] = "INVALID"
        return res
    res["planar"] = planar
    y = [Fraction(s) for s in witness["weights"]]
    inmask = [0] * n
    for u, v in arcs:
        inmask[v] |= 1 << u
    N = 1 << n
    acyc = bytearray(N)
    acyc[0] = 1
    for S in range(1, N):
        T = S
        while T:
            low = T & -T
            v = low.bit_length() - 1
            if inmask[v] & S == 0:
                acyc[S] = acyc[S ^ low]
                break
            T ^= low
    # exact weights via a common denominator
    den = 1
    for f in y:
        a, b = den, f.denominator
        while b:
            a, b = b, a % b
        den = den * f.denominator // a
    wi = [int(f * den) for f in y]
    wsum = [0] * N
    best = -1
    gir = None
    for S in range(1, N):
        low = S & -S
        wsum[S] = wsum[S ^ low] + wi[low.bit_length() - 1]
        if acyc[S]:
            if wsum[S] > best:
                best = wsum[S]
        else:
            c = bin(S).count("1")
            if gir is None or c < gir:
                gir = c
    best = max(best, 0)
    total = sum(wi)
    res["digirth"] = gir if gir is not None else "inf"
    res["total"] = Fraction(total, den)
    res["max_acyclic"] = Fraction(best, den)
    if witness["claim"] == "hs-violation":
        g = witness["g"]
        res["ratio"] = Fraction(total, best)
        res["threshold"] = Fraction(g - 1, g - 2)
        ok = planar and (gir is None or gir >= g)
        res["status"] = "INVALID" if not ok else (
            "VIOLATED" if res["ratio"] > res["threshold"] else "NOT_VIOLATED")
    else:
        x = [Fraction(s) for s in witness["lp_point"]]
        res["tau_lower"] = Fraction(total - best, den)
        res["lp_value"] = sum(a * b for a, b in zip(y, x))
        if any(t < 0 for t in x):
            feas = False
            res["min_cycle_x"] = None
        else:
            mx = None
            for S in range(1, N):
                if not acyc[S]:
                    s = sum(x[v] for v in range(n) if S >> v & 1)
                    if mx is None or s < mx:
                        mx = s
            res["min_cycle_x"] = mx
            feas = mx is None or mx >= 1
        res["lp_feasible"] = feas
        res["gap"] = res["tau_lower"] / res["lp_value"] if res["lp_value"] != 0 else None
        ok = planar and feas
        res["status"] = "INVALID" if not ok else (
            "VIOLATED" if res["gap"] is not None and res["gap"] > Fraction(3, 2)
            else "NOT_VIOLATED")
    return res


def set_is_acyclic(n, arcs, S):
    """Repeatedly delete a vertex with no in-arc from inside S."""
    S = set(S)
    if len(S) and (min(S) < 0 or max(S) >= n):
        return False
    while S:
        src = [v for v in S if not any(b == v and a in S for a, b in arcs)]
        if not src:
            return False
        S.discard(src[0])
    return True


def as_strings(res):
    out = {}
    for k, v in res.items():
        if isinstance(v, Fraction):
            out[k] = str(v)
        else:
            out[k] = v
    return out


if __name__ == "__main__":
    with open(sys.argv[1]) as fh:
        w = json.load(fh)
    planar = sys.argv[2] == "planar" if len(sys.argv) > 2 else True
    print(json.dumps(as_strings(analyse(w, planar))))
