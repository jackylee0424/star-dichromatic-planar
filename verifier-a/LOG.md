# Verifier A, directed-fvs (HS Conj. 2 and GW Conj. 8 D-FVS): log

**Author:** Claude Opus 5.5 (sub-agent, lane "verifier A"), 2026-12-05.
**Blindness:** I did not read `../verifier-b/` or `../search/`. Inputs were
`AGENTS.md`, `docs/verification-standards.md`, `../SPEC.md`, and the earlier
`targets/bkkp-vaf/verifier-a/` (allowed by the task), whose planarity code I
adapted after re-checking it (below).
**Lean status:** none. This is a Python checker; nothing here is formalised.

## Run

```
python verify.py witness.json                    # one JSON verdict on stdout
python verify.py witness.json --method both      # force DP and B&B
python verify.py witness.json --verbose          # also print the rotation system
python verify.py witness.json --test-threshold 4/3   # test-only knob (marked in verdict)
python controls/make_controls.py                 # regenerate controls (+ brute force)
python controls/run_controls.py                  # all controls, exit 0 iff all pass
python -m pytest -q tests                        # from verifier-a/
python bench/stress_bruteforce.py 600 18 3       # differential vs brute force
python bench/dp_vs_bb.py 300 1                   # DP vs B&B, n = 20..60
python bench/bench.py 3                          # timings (bench/bench_results.md)
```

Standard library only (Python 3.12). One core per process.

## Design

| Step | Method | What certifies it |
|---|---|---|
| Parse | strict JSON: no floats, NaN, duplicate or unknown keys; `g` only for hs, `lp_point` only for gw; weights `"p"`/`"p/q"` with no sign or leading zeros; gw weights must be integers; `lp_point` entries may carry a `-` (then x is infeasible) | INVALID on any deviation |
| Simple | loops, repeated arcs, 2-cycles | INVALID |
| Planar | DMP on each biconnected block of the underlying graph, merged into one rotation system | independent check: rotations are cyclic orders of N(v); face tracing gives V - E + F = 2 per component |
| Non-planar | edge-minimal non-planar subgraph by deletion | checked directly to be a subdivision of K5 or K3,3 |
| Digirth | BFS from every vertex | shortest cycle re-checked (arcs exist, length) |
| M(y), algorithm 1 | Tarjan SCCs; per nontrivial SCC a DP over a validated nice tree decomposition. State = which bag vertices are in S + for each, the bitmask of bag vertices it reaches in the partial digraph (transitive closure). Arc u->v rejected iff v already reaches u; forget drops the vertex from all masks; join = Warshall closure of the union, rejected if reflexive. Dominated states (same pattern, pointwise smaller relation, value >=) are pruned after forget and join nodes | set re-checked acyclic by Kahn topological sort; weight recomputed |
| M(y), algorithm 2 | branch and bound on bitmasks over the whole digraph: forced exclusion of a vertex that closes a cycle with the included set (maintained reachability), exclusion of weight-0 vertices, inclusion of vertices on no cycle of the residual digraph (bitmask SCCs), splitting into strong components with fail-soft bounds, upper bound = w(undecided) - greedy weighted cycle packing (BFS shortest cycles, LP duality) | same re-check; DP and B&B must agree, else ERROR |
| gw LP | x >= 0, then exact Dijkstra (Fraction) on the split graph from every s_out to s_in; min cycle = x_s + dist | Dijkstra labels re-checked as a feasible potential (a dual certificate of each lower bound); minimising cycle re-checked |
| Decision | see below | a would-be VIOLATED is always re-run with both algorithms |

Method `auto` (default): B&B always; DP too when every SCC decomposition has
width <= 15 (recorded in `certificates.max_acyclic.algorithms`).

Decision rules:
- hs: INVALID if not planar or digirth < g; else VIOLATED iff
  total/M > (g-1)/(g-2) (strict, exact).
- gw: INVALID if not planar or not lp_feasible; else VIOLATED iff
  (total - M)/sum w x > 3/2. If sum w x = 0 the gap is null and the status
  NOT_VIOLATED (and a feasible x of value 0 with tau > 0 would be an ERROR).

Planarity code: adapted from `targets/bkkp-vaf/verifier-a/verify.py`. I
re-checked: the DMP fragment choice (a fragment with no admissible face
means non-planar; a fragment with one admissible face is forced), the face
split `face1 = f[a..b] + reversed path interior`, `face2 = f[b..] + a + path
interior` (consistent orientation), the iterative Hopcroft-Tarjan block
recursion, and that the final answer never relies on DMP: the rotation
system is checked by genus via Euler, and the Kuratowski subgraph is checked
structurally. A DMP bug would show up as ERROR, not as a wrong verdict.

## Session 2026-12-05

- Wrote `verify.py`, `gen.py` (test generators), `controls/` (generator,
  brute force, expected values, runner), `tests/test_verify.py`, `bench/`.
- First smoke test seemed to hang; cause was a stray `cat >` in my shell
  command waiting on stdin, not the verifier.
- Random orientations of random triangulations are easy (DP width <= 7,
  B&B < 0.1 s at n = 60). The hard family is the face-cyclic triangulated
  annulus (every triangle a directed 3-cycle): min-fill width 14 at
  n = 60 (6 x 10), where the plain DP had 2.26M states and took 80 s.
  Adding dominance pruning cut it to 0.11-0.24M states and 6-13 s; tested
  equal to the unpruned DP in pytest.
- More elimination tries (24 -> 200) did not lower the width of the 6 x 10
  annulus below 14.

## Results (2026-12-05)

### Controls (`python controls/run_controls.py`): 58/58 pass

Expected values: closed forms in `controls/make_controls.py` (each with its
reason in `expected.json`), and for every parsing control with n <= 20 the
brute force over all 2^n subsets (`controls/bruteforce.py`, no shared code),
which agreed with every closed form (`source` = bf). The GW tight family's
tau* = 2 is certified by the primal x (1/2 on the hubs; brute-force min
cycle weight 1) and by the dual packing 1/3 on each of the 6 triangles,
checked in `make_controls.py`. Times include Python start-up (~0.13 s).

| control | expected | got | ratio/gap | result |
|---|---|---|---|---|
| c3_uniform_g3_spec (SPEC: directed 3-cycle) | NOT_VIOLATED | NOT_VIOLATED | 3/2 (M = 2, digirth 3) | PASS |
| c3/c4/c5/c6/c8/c12_uniform_gk (SPEC: C_k) | NOT_VIOLATED | NOT_VIOLATED | k/(k-1), digirth k | PASS (6) |
| c5_weighted_g5 | NOT_VIOLATED | NOT_VIOLATED | 20/19 | PASS |
| c3_g4, c4_g5 (digirth < g) | INVALID | INVALID | 3/2, 4/3 | PASS |
| c3_test_threshold_4_3 (test knob) | VIOLATED | VIOLATED | 3/2 | PASS |
| c3_c4_disjoint_g3 | NOT_VIOLATED | NOT_VIOLATED | 7/5 | PASS |
| single_vertex | NOT_VIOLATED | NOT_VIOLATED | 1 | PASS |
| tt4_uniform_g5, tt4_weighted_g3 (SPEC: transitive tournament) | NOT_VIOLATED | NOT_VIOLATED | 1 (M = total) | PASS |
| tt5_nonplanar (TT5, K5 underlying) | INVALID | INVALID | 1 | PASS |
| tt4_gw_zero_lp | NOT_VIOLATED | NOT_VIOLATED | gap null | PASS |
| gw_k4_triangles_uniform (SPEC: GW tight family) | NOT_VIOLATED | NOT_VIOLATED | tau 3, LP 2, gap 3/2 | PASS |
| gw_k4_triangles_heavy_x | NOT_VIOLATED | NOT_VIOLATED | 3/2 | PASS |
| gw_k4_triangles_test_threshold (test knob 4/3) | VIOLATED | VIOLATED | 3/2 | PASS |
| gw_k4_triangles_infeasible (SPEC: x lowered) | INVALID | INVALID | lp_feasible false, min cycle 3/4 | PASS |
| gw_k4_triangles_negative_x | INVALID | INVALID | lp_feasible false | PASS |
| hs_k4_triangles_uniform_g3 | NOT_VIOLATED | NOT_VIOLATED | 10/7 | PASS |
| k33_cyclic_hs_g4, k33_cyclic_gw, k33_subdivided_hs_g4 (SPEC: K3,3) | INVALID | INVALID | 6/5, 1/3, 15/14 | PASS |
| two_cycle, two_cycle_gw (SPEC: 2-cycle), loop, repeated_arc | INVALID | INVALID | - | PASS |
| grid4x4_face_cyclic_g4 | NOT_VIOLATED | NOT_VIOLATED | 4/3 | PASS |
| tri4x4_face_cyclic_g3 | NOT_VIOLATED | NOT_VIOLATED | 31/25 | PASS |
| tri4x4_gw_half | NOT_VIOLATED | NOT_VIOLATED | 5/8 | PASS |
| cyl3x6_face_cyclic_g3 | NOT_VIOLATED | NOT_VIOLATED | 9/7 | PASS |
| 24 parser/hypothesis rejections (`bad_*`) | INVALID | INVALID | - | PASS |

### Tests

`python -m pytest -q tests`: 41 passed (~15 s). Covers the controls and
the CLI; 250 random cases (n <= 13) and full verdicts at n = 16, 17, 18
against brute force; DP = B&B on six families at n = 40-60 with three
weight types; pruned DP = unpruned DP; both algorithms against brute force
on random non-planar digraphs; a DP/B&B disagreement gives ERROR; a would-be
violation is re-run with both algorithms; planarity certificates on planar
families (up to n = 60) and on K5, K3,3, K6, Petersen and triangulation plus
an edge; the rotation and Kuratowski checkers reject bad certificates;
digirth and min x-weight cycle against brute force on random digraphs; the
LP boundary x = 1/3 on a face-cyclic triangular lattice (feasible, min 1)
and 333/1000 on one vertex (infeasible); strict rational parsing;
determinism; strict threshold.

### Differential against brute force (`bench/stress_bruteforce.py`)

All fields the brute force computes (status, n, m, simple, planar,
digirth, total, max_acyclic, ratio, threshold, tau_lower, lp_value,
lp_feasible, min_cycle_x, gap) plus an independent acyclicity and weight
check of the returned set. Families: random triangulation subgraphs,
random digirth >= 4, face-cyclic grids and triangular lattices, and random
planar digraphs plus a disjoint oriented K3,3 or K5 (non-planar by
construction); random relabelling; hs and gw with random x (feasible,
uniform 1/d, or arbitrary including negative).

- 1500 cases, n <= 14, seed 1: 0 mismatches (630 INVALID, 870 NOT_VIOLATED); 7.5 s.
- 150 cases, n <= 18, seed 2: 0 mismatches; 8.5 s.
- 600 cases, n <= 18, seed 3: 0 mismatches (270 INVALID, 330 NOT_VIOLATED); 34 s.
- Mutation check: an off-by-one digirth was caught in 64 of 100 random cases.

DP against B&B (`bench/dp_vs_bb.py 300 1`, n = 20-60, six families, three
weight types): 300/300 agree, 20 s.

### Timings (`bench/bench_results.md`, default `auto`, full verdict, one core)

Median / max seconds over 3 random instances (1 for deterministic graphs
with uniform weights); the DP dominates when it runs.

| family | n = 20 | n = 40 | n = 60 | DP width at 60 |
|---|---|---|---|---|
| random triangulation | 0.01-0.02 | 0.04-0.06 | 0.10-0.24 | 4-7 |
| triangulation, 80% of edges | 0.01 | 0.02-0.06 | 0.06-0.12 | 3-6 |
| random digirth >= 4 | 0.01 | 0.01-0.04 | 0.03-0.11 | 2-5 |
| face-cyclic grid (6 x 10 at 60) | 0.01 | 0.05-0.06 | 0.14-0.24 | 6 |
| face-cyclic triangular lattice | 0.02 | 0.07-0.08 | 0.20-0.29 | 8 |
| face-cyclic triangulated annulus | 0.03 | 0.41-0.70 | 7.9-19.9 | 14 |

B&B alone took at most 0.2 s on every benchmark instance.

## SPEC ambiguities (reported, SPEC not edited)

1. **Status when a hypothesis fails other than planarity/simplicity.** The
   SPEC names INVALID only for the non-planar and 2-cycle controls. I also
   return INVALID for hs with digirth < g and for gw with an infeasible
   (or negative) LP point; NOT_VIOLATED only when every hypothesis holds.
   Verifier B may choose NOT_VIOLATED for these.
2. **gw weights:** the SPEC says "integer weights w" but the format says
   `"p/q"`. I require integer values (`"4/2"` accepted as 2) and return
   INVALID otherwise. The gap is scale-invariant, so this only matters for
   agreement with verifier B.
3. **lp_point sign:** I accept `"-p/q"` in `lp_point` (then lp_feasible =
   false, INVALID); weights never take a sign.
4. **Digirth of an acyclic digraph:** reported as the string `"inf"`.
5. **lp_value = 0:** gap reported as null, status NOT_VIOLATED.
6. **Field names not fixed by the SPEC:** the maximising set is
   `max_acyclic_set`; extra keys `claim`, `g`, `threshold` (also for gw:
   `"3/2"`), `min_cycle_x`, `reasons`, `certificates`, `witness_sha256`,
   and `TEST_THRESHOLD_NOT_SPEC` when the test knob is used.
7. **Key strictness:** `g` in a gw witness and `lp_point` in an hs witness
   are rejected as unknown keys.
8. **All-zero weights, n = 0:** INVALID (y must be nonzero; n must be >= 1).
9. **Rationals** are printed reduced, `p` when the denominator is 1.
10. For INVALID inputs that are simple, every field is still computed
    (ratio, M, gap), as in the K3,3 and TT5 controls; non-simple inputs stop
    after the simplicity check.
11. The GW tight family control: "every edge replaced by a directed
    triangle" read as K4 kept, plus one new vertex per edge u -> v with
    v -> x -> u. The 4 triangles of K4 itself cannot all be directed (a
    4-tournament has at most 2 cyclic triangles). With unit weights tau = 3,
    tau* = 2, ratio exactly 3/2.
12. No SPEC control can produce VIOLATED (the conjectures are open), hence
    the test-threshold controls.

## Limitations

- No proof-assistant check; Lean status: none.
- Not run against verifier B (blind by design); the lead should run the
  differential on `status` and every exact field.
- Running time is not bounded by a theorem. DP cost grows fast with
  decomposition width (width 14: 8-20 s, 0.1-0.24M states); for width > 15,
  `auto` runs B&B only (the DP still runs on any would-be VIOLATED, at any
  width, and might then be slow). B&B has no node budget.
- Planarity, digirth and the LP check each rely on a single algorithm plus
  a certificate check (Euler/Kuratowski, cycle re-check, potential check),
  not on two independent algorithms.
- The brute force does not test planarity; planarity in the differential is
  known by construction.
- `gen.py` and `bench/` are test-only; they are not part of the verdict.
