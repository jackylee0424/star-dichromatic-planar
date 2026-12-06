# Verifier A (Claude Opus 5.5)

`verify.py`, `gen.py`, `LOG.md`, `controls/`, `tests/` and `bench/` are verbatim copies of the
verifier A written for this project in our research repository. It was written by a Claude
Opus 5.5 agent blind to verifier B and to all search code, against a specification frozen before
any search ([`../SPEC.md`](../SPEC.md)). Standard library only (Python 3.8+), exact integer and
`Fraction` arithmetic.

**What it checks.** A witness `{"claim": "hs-violation", "n", "arcs", "g", "weights", "note"}`:

- simple: no loops, repeated arcs or 2-cycles;
- planar: Demoucron–Malgrange–Pertuiset on each biconnected block, merged into a rotation system
  that is then checked independently (V − E + F = 2 per component); a non-planar input yields a
  Kuratowski subgraph, checked directly;
- digirth, by BFS from every vertex, with the shortest cycle re-checked;
- M(y), the maximum weight of an acyclic set, by **two** exact algorithms that must agree: a DP
  over a tree decomposition of each strong component (state: which bag vertices are kept and the
  reachability relation among them), and a branch and bound with a cycle-packing bound. The
  maximising set is re-checked by a topological sort;
- the verdict: VIOLATED iff planar, simple, digirth ≥ g and y(V)/M(y) > (g−1)/(g−2).

With unit weights, M = α(D), the largest acyclic set, and y(V)/M = n/α ≤ χ_f(D) ≤ χ*(D).

**Recorded outputs** (`outputs/`, produced by `../run_verifiers.py`):

| Witness | status | digirth | max_acyclic | ratio | threshold | time |
|---|---|---|---|---|---|---|
| `H1-g6` | VIOLATED | 6 | 44 | 14/11 | 5/4 | 470 to 490 s (DP and B&B agree; B&B 3.0M nodes) |
| `H1-g7`, `H1-g8` | **no output**: stopped unfinished, in two separate attempts, after more than 40 and 57 minutes | | | | | |
| `C4coat-g<g>`, g = 4..10 | NOT_VIOLATED | g | 4g − 8 | (g−1)/(g−2) | (g−1)/(g−2) | < 1 s each |

NOT_VIOLATED is the expected verdict for the equality graphs: there the ratio *equals* the
threshold, which is the point (it gives χ_f ≥ (g−1)/(g−2)). For those files the verifier reads a
copy in its format with unit weights (`../run_verifiers.py`).

**Its own tests** (from this directory):

```sh
python controls/run_controls.py      # 58 controls (closed forms and brute force), all pass
python -m pytest -q tests            # 41 tests, needs pytest
python bench/stress_bruteforce.py 600 18 3   # differential against brute force
```

See [`LOG.md`](LOG.md) for the design, the controls and the timings. The file also handles a
second claim type (`gw-dfvs-violation`, the D-FVS part of a Goemans–Williamson conjecture) that is
not used here.
