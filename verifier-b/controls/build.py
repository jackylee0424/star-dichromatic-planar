"""Regenerate fixtures and independent subset-oracle expectations."""
import json
import random
from hard import frontier, hard_cases
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).parent
expected = {}


def fixture(name, n, arcs, weights=None, g=3, x=None, d=None, invalid=None):
    weights = weights or ['1']*n
    obj = dict(n=n, arcs=arcs, weights=weights)
    hs = x is None
    obj.update(dict(claim='hs-violation',g=g) if hs else
               dict(claim='gw-dfvs-violation',lp_point=x))
    (ROOT/(name+'.json')).write_text(json.dumps(obj)+'\n')
    e = dict(n=n,m=len(arcs),status='INVALID' if invalid else 'NOT_VIOLATED',
             simple=invalid!='simple')
    expected[name] = e
    if not e['simple']:
        return
    e['planar'] = invalid != 'planar'
    e['digirth'] = d or 'inf'
    if not e['planar']:
        return
    # Enumerate all subsets, growing a DAG by its last vertex.
    incoming = [0]*n
    for u,v in arcs:
        incoming[v] |= 1<<u
    valid = bytearray(1<<n)
    valid[0] = 1
    w = list(map(Fraction,weights))
    opt = Fraction(0)
    for mask in range(1,1<<n):
        for i in range(n):
            bit = 1<<i
            # First vertex has no incoming edge from remaining vertices.
            if mask & bit and not incoming[i]&mask and valid[mask^bit]:
                valid[mask] = 1
                opt = max(opt,sum(w[j] for j in range(n) if mask>>j&1))
                break
    total = sum(w)
    e.update(total=str(total),max_acyclic=str(opt))
    if hs:
        e.update(ratio=str(total/opt),threshold=str(Fraction(g-1,g-2)))
    else:
        lp = sum(a*Fraction(b) for a,b in zip(w,x))
        e.update(tau_lower=str(total-opt),lp_value=str(lp),lp_feasible=not invalid,
                 gap=str((total-opt)/lp) if lp else None)


def main():
    for k in (3,5):
        fixture('cycle'+str(k),k,[(i,(i+1)%k) for i in range(k)],g=k,d=k)
    edges = list(combinations(range(4),2))
    fixture('tournament',4,edges)
    arcs = edges + [arc for i,(u,v) in enumerate(edges)
                    for arc in [(v,4+i),(4+i,u)]]
    fixture('gw_tight',10,arcs,x=['1/2']*4+['0']*6,d=3)
    fixture('gw_lowered',10,arcs,x=['0']+['1/2']*3+['0']*6,d=3,invalid='lp')
    fixture('gw_zero',3,[(0,1)],x=['0']*3)
    fixture('k33',6,[(i,j) for i in range(3) for j in range(3,6)],invalid='planar')
    for name,arcs in [('two_cycle',[(0,1),(1,0)]),('loop',[(0,0)]),
                      ('duplicate',[(0,1),(0,1)])]:
        fixture(name,2,arcs,invalid='simple')
    for seed,n in [(7,12),(19,16)]:
        # Stacked triangulation with a planted directed outer triangle.
        rng = random.Random(seed)
        faces = [(0,1,2)]
        arcs = [(0,1),(1,2),(2,0)]
        for v in range(3,n):
            f = faces.pop(rng.randrange(len(faces)))
            for i,u in enumerate(f):
                arcs.append((u,v) if rng.randrange(2) else (v,u))
                faces.append((u,v,f[i-1]))
        fixture('planted'+str(n),n,arcs,[str(Fraction(rng.randrange(10),3))
                                         for _ in range(n)],d=3)
    for n,g,arcs,weights in hard_cases():
        name = 'cylinder'+str(n)
        opt = frontier(n, arcs, weights)
        if n == 20:
            fixture(name,n,arcs,list(map(str,weights)),g=g,d=g)
            assert expected[name]['max_acyclic'] == str(opt)
        else:
            obj = dict(claim='hs-violation', n=n, arcs=arcs, g=g,
                       weights=list(map(str,weights)))
            (ROOT/(name+'.json')).write_text(json.dumps(obj)+'\n')
            total = sum(weights)
            expected[name] = dict(n=n,m=len(arcs),simple=True,planar=True,
                                  digirth=g,total=str(total),max_acyclic=str(opt),
                                  ratio=str(Fraction(total,opt)),threshold=str(Fraction(g-1,g-2)),
                                  status='NOT_VIOLATED')
    # All 2x2 cells are directed. Twenty disjoint cells force 20
    # deletions. Deleting their odd-row/odd-column corners attains it:
    # every surviving odd-parity vertex is a source or a sink.
    arcs = []
    for v in range(80):
        r,c = divmod(v,8)
        if c<7:
            arcs.append((v,v+1) if (r+c)%2==0 else (v+1,v))
        if r<9:
            arcs.append((v,v+8) if (r+c)%2==1 else (v+8,v))
    obj = dict(claim='hs-violation', n=80, arcs=arcs, g=4,weights=['1']*80)
    (ROOT/'grid80.json').write_text(json.dumps(obj)+'\n')
    expected['grid80'] = dict(n=80,m=142,simple=True,planar=True,digirth=4,
                              total='80',max_acyclic='60',ratio='4/3',
                              threshold='3/2',status='NOT_VIOLATED')
    (ROOT/'expected.json').write_text(json.dumps(expected,indent=2)+'\n')


if __name__=='__main__':
    main()
