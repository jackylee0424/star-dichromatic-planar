"""Median of seven serial runs per stage (milliseconds)."""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter

from hard import frontier

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import maximum, planar_certificate


def measure(fn):
    samples = []
    for _ in range(7):
        start = perf_counter()
        value = fn()
        samples.append(1000*(perf_counter()-start))
    return value, median(samples)


if __name__ == '__main__':
    print('case n m digirth M optimizer_ms planarity_ms frontier_ms cli_ms')
    for case in ('cylinder20','cylinder40','cylinder56','cylinder80','grid80'):
        path = HERE/f'{case}.json'
        obj = json.loads(path.read_text())
        n = obj['n']
        arcs = obj['arcs']
        weights = list(map(Fraction,obj['weights']))
        adj = [set() for _ in weights]
        for u,v in arcs:
            adj[u].add(v)
        if case == 'grid80':
            opt, oracle_ms = 60, None  # Disjoint-square packing certificate.
        else:
            opt, oracle_ms = measure(lambda: frontier(n,arcs,weights))
        chosen, solve_ms = measure(lambda: maximum(adj,weights))
        cert, plane_ms = measure(lambda: planar_certificate(n,arcs))
        raw, cli_ms = measure(lambda: subprocess.check_output(
            [sys.executable,HERE.parent/'verify.py',path]))
        verdict = json.loads(raw)
        assert cert[0] and verdict['status']=='NOT_VIOLATED'
        assert opt==sum(weights[v] for v in chosen)==Fraction(verdict['max_acyclic'])
        print(case,n,len(arcs),verdict['digirth'],opt,
              *(round(t,2) if t is not None else '-' for t in (solve_ms,plane_ms,oracle_ms,cli_ms)))
