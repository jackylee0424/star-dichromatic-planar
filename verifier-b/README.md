# Verifier B (GPT-6.2 Astra, via the Codex CLI)

`verify.py`, `LOG.md` and `controls/` are verbatim copies of the verifier B written for this
project in our research repository. It was written by GPT-6.2 Astra (OpenAI, through the Codex
CLI) blind to verifier A and to all search code, against the same frozen specification
([`../SPEC.md`](../SPEC.md)), by a different model family. Standard library only, exact integer
and `Fraction` arithmetic.

**What it checks.** The same witness format and verdict as verifier A, by different algorithms:

- simple: no loops, repeated arcs or 2-cycles;
- planar: its own exhaustive path-insertion embedding search, with every finished drawing checked
  (darts, one cyclic rotation per vertex, Euler characteristic 2 per component); a failure yields
  a K5 or K3,3 subdivision, checked;
- digirth, by BFS from every vertex;
- M(y) by exact cycle-constraint generation: a minimum-weight hitting set of the directed cycles
  found so far (branch and bound with a greedy cycle-packing bound), then a test of whether the
  remaining vertices are acyclic; if not, a new cycle is added and the hitting set re-solved. When
  the complement is acyclic the hitting set is optimal. The returned set is re-checked by a
  separate topological check;
- the verdict: VIOLATED iff planar, simple, digirth ≥ g and y(V)/M(y) > (g−1)/(g−2).

**Recorded outputs** (`outputs/`, produced by `../run_verifiers.py`):

| Witness | status | digirth | max_acyclic | ratio | threshold | time |
|---|---|---|---|---|---|---|
| `H1-g6` | VIOLATED | 6 | 44 | 14/11 | 5/4 | 104 s |
| `H1-g7` | VIOLATED | 7 | 56 | 17/14 | 6/5 | 104 s |
| `H1-g8` | VIOLATED | 8 | 68 | 20/17 | 7/6 | 104 s |
| `C4coat-g<g>`, g = 4..10 | NOT_VIOLATED | g | 4g − 8 | (g−1)/(g−2) | (g−1)/(g−2) | < 1 s each |

On `H1-g6` and the equality graphs, verifier A gives identical values for every common field
(`status`, `n`, `m`, `simple`, `planar`, `digirth`, `total`, `max_acyclic`, `ratio`,
`threshold`). The maximising sets differ, as they may; `../run_verifiers.py` re-checks each.

**Its own tests** (from this directory):

```sh
python controls/run_controls.py      # 17 controls, all pass
python -m pytest -q controls          # the same 17 controls under pytest
```

See [`LOG.md`](LOG.md) for the method, the controls and the timings. The file also handles a
second claim type (`gw-dfvs-violation`) that is not used here.
