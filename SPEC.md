# SPEC: weighted acyclic-set bounds for planar digraphs

Frozen 2026-12-05 by the lead (Claude Opus 5.5), before any search.
Change only through the Amendments section at the end. The statements are
taken from `research/fractional-targets-2026-12-05.md`. A source agent
re-reads the papers before any announcement (`SOURCES.md`). If the
wording differs, the lead files an amendment; witnesses are never adapted
to the wording.

## Definitions

- **Digraph D = (V, A):** simple, so no loops, no multi-arcs and no
  2-cycles. The underlying graph G(D) has an edge for each arc.
- **D is planar** iff G(D) is planar.
- **Digirth:** the length of a shortest directed cycle (∞ if acyclic).
- **Acyclic set:** S ⊆ V such that D[S] has no directed cycle.
- **Weights:** y : V → Q≥0, not all 0. M(y) = max over acyclic S of y(S).
- **Fractional dichromatic number:** χ_f(D) = min Σ_S x_S over acyclic S,
  with x ≥ 0 and Σ_{S∋v} x_S ≥ 1 for each v.
  - **Weak duality:** χ_f(D) ≥ y(V)/M(y) for every y.
- **Weighted directed FVS (D-FVS):** τ_w(D) = min w(T) over sets T
  meeting every directed cycle, so τ_w = w(V) − M(w).
  - **The cycle LP:** τ*_w(D) = min Σ w_v x_v over x ≥ 0 with
    Σ_{v∈C} x_v ≥ 1 for every directed cycle C.

## Targets (frozen statements)

**H. Hochstättler–Steiner, "The star dichromatic number",
arXiv:1809.00142, Conjecture 2:**
"For every planar digraph D of digirth at least g ≥ 3, we have
χ*(D) ≤ (g−1)/(g−2)."
- **Their Theorem 5:** χ_f(D) ≤ χ*(D).
- **Witness:** a planar digraph of digirth ≥ g and weights y with
  y(V)/M(y) > (g−1)/(g−2).
- **Priority:** g = 4 (threshold 3/2) and g = 5 (threshold 4/3), which
  are open and tight at the uniform level (Dreyer–Pinlou–Valicov 2026).
- **Side check:** g ≥ 6 may already follow from Dreyer–Pinlou–Valicov,
  arXiv:2605.12279, Thm 9. If so, an explicit member with an exact fvs is
  a certificate, credited to them.

**GW. Goemans–Williamson, "Primal-dual approximation algorithms for
feedback problems in planar graphs", IPCO 1996 / Combinatorica 1998,
Conjecture 8, the D-FVS part:**
- **Statement:** for vertex-weighted planar digraphs the integrality gap
  τ_w/τ*_w of the directed-cycle LP is at most 3/2. In their words, "we in
  fact conjecture that the ratio cannot be greater than 3/2".
- **Witness:** a planar digraph, integer weights w, an exact lower bound
  τ_w ≥ T (via M(w) = w(V) − T), and a rational LP-feasible x with
  Σ w x = L, such that T/L > 3/2.
- **Also to be checked against the paper:** whether the same conjecture
  covers undirected FVS and odd-cycle transversal (BIP), and the exact LP
  meant.

## Witness format (JSON)

```json
{"claim": "hs-violation" | "gw-dfvs-violation",
 "n": 30, "arcs": [[u, v], ...],
 "g": 4,                       // hs only: claimed digirth lower bound
 "weights": ["p/q", ...],      // y (hs) or w (gw), length n
 "lp_point": ["p/q", ...],     // gw only: x, length n
 "note": "optional"}
```

## Verdict (one JSON object)

- `status`: VIOLATED | NOT_VIOLATED | INVALID | ERROR.
- `n`, `m`, `planar`, `simple`, `digirth`.
- `total` = y(V) or w(V); `max_acyclic` = M(·), with a maximising set
  that is checked acyclic.
- **hs:** `ratio` = total/max_acyclic and `threshold` = (g−1)/(g−2).
  VIOLATED iff planar, simple, digirth ≥ g and ratio > threshold.
- **gw:** `tau_lower` = total − max_acyclic, `lp_value` = Σ w x,
  `lp_feasible` (bool) and `gap` = tau_lower/lp_value. VIOLATED iff
  planar, simple, lp_feasible and gap > 3/2.
- Exact rationals as strings.

## Exact requirements

- **Planarity:** an exact test with a certificate: an embedding checked
  with Euler, or a Kuratowski subgraph.
- **Digirth:** BFS from every vertex.
- **M(y):** a complete exact algorithm, with a proof of optimality by
  complete search. A solver status alone is not enough. Must handle
  n ≤ 60.
- **LP feasibility of x:** check that every directed cycle C has
  Σ_{v∈C} x_v ≥ 1, i.e. the minimum x-weight directed cycle has weight
  ≥ 1. Use exact Dijkstra on vertex weights, split vertices, or an exact
  equivalent.

## Controls (expected values from closed forms or brute force)

- **A directed 3-cycle:** M = 2, χ_f ratio 3/2 with uniform y; digirth 3.
- **A directed C_k:** ratio k/(k−1), digirth k.
- **A transitive tournament:** acyclic, so M = total and the ratio is 1.
- **GW tight family:** K₄ with every edge replaced by a directed triangle,
  oriented so all triangles are directed cycles. If it is planar and
  simple, check τ/τ* = 3/2 (the conjectured extremal value) by brute
  force.
- **Non-planar:** an orientation of K₃,₃ is INVALID.
- **Not simple:** a 2-cycle (u→v, v→u) is INVALID.
- **Infeasible LP point:** a gw witness with x lowered on one cycle gives
  lp_feasible = false.
- **Planted test:** random small planar digraphs (n ≤ 18), checked
  against brute force over all 2^n subsets.

## Certification

Two verifiers written blind to each other (different model families)
must agree on `status` and on every exact field. Then a source re-read
and a novelty check, and Lean as for W12.

## Amendments
- **2026-12-05 (lead), amendment 1: source corrections (`SOURCES.md`).
  The statements and criteria are unchanged.**
  - **Numbering:**
    - Hochstättler–Steiner: "Conjecture 2" and "Theorem 5" are arXiv
      numbers. The published version (DMGT 42(1), 2022) has Conjecture 25
      and Theorem 10, with identical wording.
    - Goemans–Williamson: "Conjecture 8" is the IPCO 1996 numbering, which
      reads "ρ_FVS = 3/2, ρ_D-FVS = 3/2 and ρ_BIP = 3/2". ρ is the
      integrality gap of the plain cycle LP over non-negatively
      vertex-weighted planar simple instances.
    - The quote begins "We", with a capital.
  - **Hochstättler–Steiner allow parallel and anti-parallel arcs.** With
    digirth ≥ 3 there are no digons, and parallel arcs do not affect
    acyclicity, so the simple-only format loses nothing.
  - **New side target GW-FVS (undirected).** By GW's own remark (p. 159),
    ρ_FVS = 3/2 implies every planar graph has an FVS of size ≤ n/2. The
    Albertson–Berman counterexamples (arXiv:2608.23260: n = 29, largest
    induced forest 14) therefore give τ = 15 and τ* ≤ 29/3 (x ≡ 1/3), a gap
    of at least 45/29 > 3/2.
    - **Certification:** both bkkp-vaf verifiers (planar = true,
      uniform-weight max_forest = 14, per bkkp-vaf amendment 4), plus
      the lead's check that x ≡ 1/3 is feasible (girth ≥ 3).
    - **Credit:** the counterexample is theirs; the consequence is ours to
      note.
  - **Side target HS g ≥ 6:** Dreyer–Pinlou–Valicov's H_1 (g = 6,
    n = 56, fvs = 12) would give χ_f ≥ 56/44 = 14/11 > 5/4. It is certified
    by both directed verifiers with uniform weights. Credit DPV.
