# LOG: Lean proof that Hochstättler–Steiner Conjecture 2 is false (g = 6, 7, 8); equality g = 4..10

Agent: Claude Opus 5.5 (sub-agent of the lead), 2026-12-05. Lean 4.29.1, Mathlib v4.29.1 (same
toolchain and package revisions as the Lean proof in the planar-fvs-lp-gap repository). Built on
Linux (WSL) outside the source tree, with Mathlib packages reused from an earlier build: no
network, no Mathlib rebuild. At most 8 Lean threads.

*Note for this public copy:* the log was written in the research repository. The witness files it
mentions are, in this repository, `../witnesses/H1-g6.json`, `H1-g7.json`, `H1-g8.json` (the DPV
`H_1` and its shifts) and `../witnesses/C4coat-g<g>.json` (the equality graphs), byte for byte.

## Sources re-read

- **HS arXiv:1809.00142 v3** (PDF text extracted, read 2026-12-05):
  - Def. 4, `(k, d) ∈ ℕ², k ≥ d`;
  - Defs. 5, 6, the real form;
  - Prop. 4, `χ* = inf k/d`;
  - Thm 5 and its proof, with `0 < d ≤ k`;
  - Conjecture 2 and the "In other words" sentence;
  - p. 1 conventions.
- **Found while reading:** Def. 5 is degenerate at `p = 1` (see README caveats).
- **DPV arXiv:2605.12279 v2:** Def. 32 (coatings), Lemma 35 (exchange), Cor. 36 (fvs ≥ n_G),
  Thm 40.

## Design decisions

- **Statement.**
  - Mathlib `Digraph`.
  - Cycles are ℕ-indexed closed walks with distinct vertices. This makes shortcutting and
    concatenation easy.
  - Both forms of `χ*` are formalised and proved equal. The refutation is stated for both, plus
    HS's colouring reformulation.
- **Lower bound.** `χ* ≥ χ_f ≥ n/α`, through HS Thm 5 proved in general and weak duality.
- **Acyclic-set bound.** This is DPV's own proof (Lemma 35 + Cor. 36), formalised: a general
  exchange lemma plus kernel checks. No large search tree.

## Milestones

### M1: a plain branch and bound fails (negative result)

Tools for this milestone, kept for reproducibility and not used by the proof:
- `gen/allcycles.py`: enumerates the directed cycles;
- `gen/bb.py`: Python mirror of `chkG`;
- `gen/bbc.cpp`: C++ mirror of `chkG`;
- `gen/grow.py`: cycle-growing loop;
- `gen/bbx.cpp`, `gen/mkcyc.py`: the experimental variant and its inputs;
- `gen/links.py`: first link-vertex finder (superseded by `gen/gen_data.py`).

- **Mirrors used:** the exact C++ mirror of `chkG` (`gen/bbc.cpp`) and an experimental variant
  (`gen/bbx.cpp`). The goal was "acyclic sets ≤ 44" on `H_1`.
- **Results:**
  - With all directed cycles of length ≤ 8 (106), the first iteration of the grow loop of gw-fvs
    ran 59.3M nodes with 20.5M failing leaves.
  - Pure-Python run with the 784 cycles of length ≤ 14: 61.2M nodes, 158,632 failing leaves,
    15 min.
  - `bbx`, with `r`-fold greedy packings (r ≤ 3), max-cycle branching and cycles up to length 14
    or 20: over 3M nodes in every configuration, without closing.
- **Why:** `H_1` has 932,428 directed cycles. The LP bound is weak: `x ≡ 1/6` is feasible, so
  `τ* ≤ 56/6 < 12`, and the packing number is far below 12.
- **Abandoned.**

### M2: DPV's exchange argument (success)

- **The observation:** all 16 link vertices of `H_1` satisfy the Lemma 35 hypotheses, and no
  link vertex is adjacent to another.
  - With all of them kept, the 12 `C_v` six-cycles have disjoint remainders. The count closes at
    once: 56 ≤ 44 + 12.
  - The same holds for `H1g7`, `H1g8` and all `E<g>` (4 links, 4 cycles).
- **Generic Lean, all of it in `Acyclic.lean`:**
  - closed walk ⇒ cycle, by strong induction on the length with shortcutting;
  - `TransGen` ⇒ not acyclic;
  - `cycle_through`: a cycle through `s` gives an in-neighbour, an out-neighbour and a path
    between them;
  - `exchange_half`, `exchange`;
  - the iteration `exists_acyclic_superset`, by strong induction on `|Links \ F|`.
- **Compilation:** it compiled after one fix.

### M3: kernel cost

- The first full build of `H1.lean` ran over 6 min at 28 GB RSS and was killed.
- **Each check timed in isolation, in s, with Mathlib loaded and about 5 s of start-up included:**

  | Check | Time (s) |
  |---|---|
  | `simple` | 41 |
  | `gen` | 44 |
  | `girth1` (arc → mask) | 38 |
  | `maxac` | 39 |
  | `links` (as `LinkOk` with `decide`) | > 300 |
  | `inj` | 6 |
  | `girth2` | 6 |
  | `pack` + `chkG` | 4 |

- **Diagnosis:** deciding `∀ e ∈ arcs, (e.2, e.1) ∉ arcs` for `arcs : List (Fin 56 × Fin 56)`
  takes 38 s and 11 GB under `import Mathlib`. Without Mathlib it takes 1 s, and with
  `List (ℕ × ℕ)` 6 s.
- **Fix:** arcs became `List (ℕ × ℕ)` (`digraphOf n arcs`, `Adj u v := (u.val, v.val) ∈ arcs`),
  and the link hypotheses became a Boolean `linksOkB` with a soundness lemma.
- **After the fix:** `H1.lean` builds in 25 s, `H1g8.lean` in 43 s.

### M4: full build (done)

- **Clean build** (`rm -rf .lake/build`, `HSLEAN_JOBS=8`): **71 s wall, 175 s user CPU, 22 s
  system, peak RSS 8.9 GB.** The machine was shared with other jobs. There are no warnings.
- **Per file:**

  | File | Time (s) |
  |---|---|
  | `H1` | 25 |
  | `H1g7` | 32 |
  | `H1g8` | 43 |
  | `E4`..`E10` | 4–11 each |
  | `RealStar` | 7 |
  | everything else | < 25 (mostly Mathlib loading) |

`#print axioms` (`HsLean/Axioms.lean`, from the build log):

```
'HsLean.hs_conjecture2_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_at6_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_real_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_real_at6_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_colour_at6_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_at7_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_conjecture2_at8_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.H1_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.hs_equality_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.fracDichromatic_le_starChromatic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.starChromaticReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'HsLean.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A `grep` of `HsLean/`, `dev/` and `HsLean.lean` for `sorry`, `native_decide`, `ofReduceBool`,
`axiom`, `implemented_by` and `extern` finds no code hits. The only hit is the word "admits" in a
docstring.

`gen/check_data.py`: all 10 data files match their JSON files (sha256, arcs in order, n, and the
colourings).

### Negative controls (done)

`dev/NegControls.lean` takes 7 s and 6.8 GB. All controls are accepted by the kernel, i.e. each
corrupted certificate is rejected:

- the final count with threshold 43, or with one packing cycle dropped: `chkG … = false`;
- "every acyclic set ≤ 43" is refuted by the 44-vertex set;
- `linksOkB` rejects swapped out-neighbours, a wrong in-neighbour, and an `a_i` that is itself
  listed;
- `girthOk 56 7 = false`, while `girthOk 56 6 = true`;
- `cycOk` rejects a non-closed list, a repeated vertex and the empty list;
- a drawing with vertices 0 and 55 swapped fails separation;
- the maximum acyclic set plus vertex 18 fails the topological-order check;
- `E4` with vertex 0 recoloured fails the colour-class check;
- `¬ (χ_f(H_1) ≤ 5/4)`, and `14/11 < 4/3`: `H_1` says nothing about g = 5.

A sanity check: appending a false claim (`girthOk 56 7 = true`) makes the file fail.

## Not done / follow-ups

- No second-model referee of the Lean statement.
- The g = 7, 8 JSON files are not yet certified by verifier B; the Lean proof certifies them.
  (Later: verifier B certified them; verifier A did not finish on them. See the top-level
  `README.md`.)
- **Novelty.** DPV do not cite HS. The consequence g ≥ 6 ⇒ HS Conjecture 2 false appears
  unnoticed (the source and novelty notes of the research repository). Re-run the novelty check
  before any announcement.
