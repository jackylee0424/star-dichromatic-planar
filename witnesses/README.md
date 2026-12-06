# The witnesses

All ten digraphs are constructions of S. Dreyer, A. Pinlou and P. Valicov, *Feedback vertex sets of
planar digraphs with fixed digirth*, [arXiv:2605.12279](https://arxiv.org/abs/2605.12279) (v2,
13 Jul 2026). The constructions are theirs. They give no machine-readable data, so we rebuilt the
graphs from their definitions and figures.

| File | Construction | g | n | m | largest acyclic set | min FVS |
|---|---|---|---|---|---|---|
| `H1-g6.json` | `H_1` of DPV Thm 51(i), §3.4.1, Fig. 22 (a 6-coating) | 6 | 56 | 104 | 44 | 12 |
| `H1-g7.json` | `H_1` shifted by r = 1 (DPV Thm 48), a 7-coating | 7 | 68 | 116 | 56 | 12 |
| `H1-g8.json` | `H_1` shifted by r = 2 (DPV Thm 48), an 8-coating | 8 | 80 | 128 | 68 | 12 |
| `C4coat-g<g>.json`, g = 4..10 | the g-coating of the 4-cycle (DPV Application 46) | g | 4g − 4 | 4g + 8 | 4g − 8 | 4 |

Formats (vertices `0 … n−1`, arcs `[tail, head]`):

- `H1-g*.json`: `{"claim": "hs-violation", "n", "arcs", "g", "weights", "note"}`, with unit
  weights written `"1/1"`. This is the input format of the two verifiers.
- `C4coat-g*.json`: `{"g", "n", "arcs", "colouring", "note"}`. `colouring[v]` is in
  `0 … g−2`, and each colour class is a feedback vertex set, i.e. a partition of the vertices into
  g − 1 FVSs. `../run_verifiers.py` gives the verifiers a copy in their format (same `n`, `arcs`
  and `g`, unit weights).
- `<name>.embedding.json`: `rotation[v]` lists the neighbours of `v` in the underlying graph in
  clockwise order of a plane embedding. They were generated once with `networkx.check_planarity`
  (networkx 3.7); `../check.py` checks them by face tracing and Euler's formula, so it does not
  matter where they came from.
- `SHA256SUMS`: `sha256sum -c SHA256SUMS` checks all the files above. The witness files are
  byte-identical to the files the verifiers and the Lean proof were run on.

## How `H_1` was rebuilt (`rebuild.py`)

`python rebuild.py` (standard library only, under a second) rebuilds all ten digraphs and checks
that their arc lists are identical, in order, to the JSON files.

- **Coatings** (DPV Def. 32 and 43). A plane skeleton G, given by a rotation system, and a
  coating function h, giving each corner (v, i) a number h(v, i) ≥ 1. Each skeleton vertex v
  becomes a clockwise directed cycle C_v through a link vertex s_e for each edge e at v and
  h(v, i) vertices in each corner. The cycles C_u and C_v of an edge e = uv share s_e, and two
  link arcs are added, from the in-neighbour of s_e on C_u to the out-neighbour of s_e on C_v
  and symmetrically.
- **`H_1` (Fig. 22).** The skeleton G_1 has 12 vertices and 16 edges: an outer, a middle and an
  inner 4-cycle and four radial edges. The vertex labels and the corner values (the blue numbers)
  were read, with their coordinates, from the PDF text layer of Fig. 22. Each value is assigned to
  the corner of the nearest skeleton vertex that contains it; the cycle edges are drawn as circle
  arcs, so at those the direction is the circle's tangent. This geometric step uses floating
  point, but only to place labels; its output is checked exactly. H_1 has 16 link vertices (one
  per skeleton edge) and 40 corner vertices, 56 in all.
- **Fidelity check against the paper.** DPV's Observation 52(2) tabulates the directed distances
  between the link vertices on the four edges of the inner 4-cycle u0 v0 w0 x0, for both H_0
  (20 vertices) and H_1. The rebuilt H_0 and H_1 reproduce that table exactly
  (`0 2 5 2 / 4 0 4 5 / 5 2 0 2 / 4 5 4 0`), and both have digirth 6, as DPV state
  (Observation 52, Lemma 50).
- **The shifts (Thm 48).** Adding r coating vertices to each corner that holds a vertex of a
  minimum FVS without link vertices turns a 6-coating of digirth 6 into a (6 + r)-coating of
  digirth 6 + r with the same fvs. The FVS used (12 corner vertices, listed in `rebuild.py`) was
  found by an exact solver with a tie-break against link vertices; DPV's Lemma 35 guarantees that
  one exists. `rebuild.py` checks that it has 12 vertices, contains no link vertex, and leaves
  H_1 acyclic.
- **The equality graphs (Application 46).** The skeleton is the 4-cycle, with corner values
  alternating (1, g − 3) and (g − 3, 1) around it (their Fig. 21), so n = 4 + 4(g − 2) = 4g − 4.
  The colourings (partitions into g − 1 FVSs) were found by a SAT search. They are checked by
  `../check.py` and in Lean; the two verifiers do not read them.

`rebuild.py` is a self-contained port of the research code that first built the graphs (which
used networkx only for a planarity test); the numbers read from Fig. 22 are unchanged.

Whatever their origin, the claims in this repository are about these explicit digraphs: the
checks and the Lean proof take the arc lists as given.
