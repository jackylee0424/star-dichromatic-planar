import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = json.loads((HERE/'expected.json').read_text())


def check(name):
    path = HERE/(name+'.json')
    obj = json.loads(path.read_text())
    raw = subprocess.check_output([sys.executable, HERE.parent/'verify.py', path])
    verdict = json.loads(raw)
    for key,value in EXPECTED[name].items():
        assert verdict[key] == value, (name,key,value,verdict)
    if verdict.get('max_set') is not None:
        vertices = verdict['max_set']
        left = set(vertices)
        assert len(vertices)==len(left) and left <= set(range(obj['n']))
        assert sum(Fraction(obj['weights'][v]) for v in left)==Fraction(verdict['max_acyclic'])
        while left:
            sinks = left - {u for u,v in obj['arcs'] if u in left and v in left}
            assert sinks
            left -= sinks


if __name__=='__main__':
    for name in EXPECTED:
        check(name)
        print(name,'PASS')
