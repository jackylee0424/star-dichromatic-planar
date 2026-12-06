# Lean proof: Hochstättler–Steiner Conjecture 2 is false (g = 6, 7, 8); equality for g = 4..10

Lean 4 v4.29.1 + Mathlib v4.29.1. There is no `sorry`, no `native_decide` and no
`Lean.ofReduceBool`. `#print axioms` (`HsLean/Axioms.lean`, printed by the build) shows only
`propext`, `Classical.choice` and `Quot.sound` for every main theorem. The development log is
[`LOG.md`](LOG.md).

**The conjecture.** W. Hochstättler, R. Steiner, *The star dichromatic number*, arXiv:1809.00142
v3, **Conjecture 2** (= Discuss. Math. Graph Theory 42(1) (2022), Conjecture 25):

> "For every planar digraph D of digirth at least g ≥ 3, we have χ*(D) ≤ (g−1)/(g−2)."

## Main theorems (`HsLean/Main.lean`)

```lean
theorem HsLean.hs_conjecture2_false          : ¬ HSConjecture2
theorem HsLean.hs_conjecture2_at6_false      : ¬ HSConjecture2At 6
theorem HsLean.hs_conjecture2_real_false     : ¬ HSConjecture2Real          -- χ* as in HS Def. 6
theorem HsLean.hs_conjecture2_colour_at6_false : ¬ HSConjecture2ColourAt 6  -- HS's "in other words"
theorem HsLean.hs_conjecture2_at7_false      : ¬ HSConjecture2At 7          -- 68 vertices, 17/14 > 6/5
theorem HsLean.hs_conjecture2_at8_false      : ¬ HSConjecture2At 8          -- 80 vertices, 20/17 > 7/6
theorem HsLean.H1_witness :
    IsPlanarDigraph H1.D ∧ DigirthGE H1.D 6 ∧ (∃ w, IsDirCycle H1.D 6 w) ∧
    (∀ F : Finset (Fin 56), IsAcyclicSet H1.D F → F.card ≤ 44) ∧
    (∃ F : Finset (Fin 56), IsAcyclicSet H1.D F ∧ F.card = 44) ∧
    (14 / 11 : ℝ) ≤ fracDichromatic H1.D ∧ fracDichromatic H1.D ≤ starChromatic H1.D ∧
    (5 / 4 : ℝ) < 14 / 11
theorem HsLean.hs_equality      : ∀ g, 4 ≤ g → g ≤ 10 → HSEqualityAt g      -- HS §5 open question
theorem HsLean.hs_equality_real : (the same with starChromaticReal)
-- general results
theorem HsLean.fracDichromatic_le_starChromatic : (∀ v, ¬ D.Adj v v) → fracDichromatic D ≤ starChromatic D   -- HS Thm 5
theorem HsLean.starChromaticReal_eq : (∀ v, ¬ D.Adj v v) → starChromaticReal D = starChromatic D          -- HS Prop 4
theorem HsLean.exchange : ...   -- DPV Lemma 35 (exchange step), for acyclic sets
```

The per-graph files `HsLean/E<g>.lean` (g = 4..10) also prove `starChromatic_eq` and
`fracDichromatic_eq : … = (g−1)/(g−2)`.

## Definitions (`HsLean/Statement.lean`, meant to be audited on its own)

| Lean | Meaning | HS source |
|---|---|---|
| `Digraph V` (Mathlib) | a relation `Adj` on a finite type | §1: loopless, parallel and anti-parallel arcs allowed |
| `IsDirCycle D k w` | `w 0 → w 1 → ⋯ → w k = w 0`, `k ≥ 1`, `w 0..w (k-1)` distinct | "directed cycles … without repeated vertices" (p. 1) |
| `DigirthGE D g` | every directed cycle has length `≥ g` | digirth = length of a shortest directed cycle |
| `IsAcyclicSet D S` | every directed cycle has a vertex outside `S` | "induces an acyclic subdigraph" |
| `IsPlanarDigraph D` | the underlying simple graph has a straight-line plane drawing | planar digraph = planar underlying graph |
| `IsAcyclicColouring D k d c` | `c : V → ZMod k`, every preimage of `{i, i+1, …, i+d−1}` acyclic | Def. 4 |
| `starChromatic D` | `sInf {k/d : 0 < d ≤ k, acyclic (k,d)-colouring exists}` | Prop. 4 (and the proof of Thm 5) |
| `starChromaticReal D` | `sInf {p ≥ 1 : acyclic p-colouring exists}`; intervals `{y : 0 < (y−a) mod p < 1}`, `a ∈ [0,p)` | Defs. 5, 6 |
| `fracDichromatic D` | `sInf` of `Σ_A x_A` over `x ≥ 0` on acyclic sets with `Σ_{A∋v} x_A ≥ 1` | Def. 7(B) |
| `HSConjecture2At g` | every finite planar `D` with `DigirthGE D g` has `starChromatic D ≤ (g−1)/(g−2)` | Conjecture 2 |
| `HSConjecture2` | `∀ g ≥ 3, HSConjecture2At g` | Conjecture 2 |
| `HSConjecture2ColourAt g` | a colouring `V → Fin (g−1)` such that every directed cycle sees every colour | the "in other words" sentence |
| `HSEqualityAt g` | a finite planar `D` with digirth exactly `g` and `starChromatic D = (g−1)/(g−2)` | §5 open question |

### Why these are faithful to HS

- **Digraphs.** HS allow parallel and anti-parallel arcs but no loops.
  - A relation forgets parallel arcs. These never change which sets are acyclic, so they never
    change `χ*` or `χ_f`.
  - Loops and anti-parallel pairs are directed cycles of length 1 and 2, so digirth `≥ g ≥ 3`
    excludes them under both readings.
  - Every HS digraph of digirth `≥ 3` is therefore a relation with the same acyclic sets, and
    conversely. The witnesses are simple anyway (`H1.simple`).
- **Planarity.** `IsPlanarDigraph` asks for a straight-line drawing of the underlying graph. This
  implies planarity, which is the only direction a refutation needs; by Fáry's theorem the two
  notions agree. The definition is the one used in the fractional-arboricity and
  planar-fvs-lp-gap proofs.
- **χ\*.** Both of HS's definitions are formalised and proved equal for every finite loopless
  digraph (`starChromaticReal_eq`, HS Proposition 4), and the conjecture is refuted in both
  forms.
  - The discrete form is HS's Proposition 4 formula with `0 < d ≤ k` (Def. 4 says `k ≥ d`; `d > 0`
    is implicit in `k/d` and explicit in the proof of Thm 5). **It carries the main refutation.**
  - **One deliberate reading** in the real form concerns the open interval of length 1 starting
    at `a`, written `{y : 0 < (y − a) mod p < 1}`. For `p > 1` this is exactly HS's
    `(a, a+1 mod p)_p` (Def. 5). For `p = 1`, HS's Def. 5 read literally has no interval of
    length 1, since `(b−a) mod 1 < 1`, and then every digraph would have an acyclic 1-colouring
    and `χ* = 1`. We read it as the circle minus a point, which is what the formula gives. This
    affects only the real form.
- **χ_f** is HS's LP (Def. 7(B)) written with `sInf`. HS's Theorem 5 (`χ_f ≤ χ*`) is proved for
  every finite loopless digraph, with HS's own LP point (`fracDichromatic_le_starChromatic`).
- **Infima.** Every `sInf` used is of a nonempty set that is bounded below, and this is proved
  (`exists_colouring_of_loopless`, `exists_pColouring_of_loopless`, and the singleton LP point).
  So no `sInf ∅ = 0` artefact can make a bound hold vacuously.
- **The refutation** needs only `χ*(H_1) > 5/4`, which follows from: every acyclic set has `≤ 44`
  of the 56 vertices; weak LP duality, `χ_f ≥ 56/44` (HS Lemma 1); and HS Theorem 5, `χ* ≥ χ_f`.

## How the proof works

- **Every acyclic set of `H_1` has at most 44 vertices** (`H1.acyclic_card_le`, via
  `acyclic_card_le_of_links` in `Graph.lean`). A plain branch and bound in the kernel was hopeless
  here (over 60 million nodes without closing; `LOG.md`, milestone M1), so the proof formalises
  Dreyer–Pinlou–Valicov's own argument (their Lemma 35 and Corollary 36):
  - **Exchange** (`Acyclic.lean`: `exchange`, `exists_acyclic_superset`). A *link vertex* `s` has
    in-neighbours exactly `a1, a2` and out-neighbours `b1, b2`, with arcs `a1 → b1` and `a2 → b2`.
    If `F` is acyclic and `s ∉ F`, then `F − a1 + s` or `F − a2 + s` is acyclic: otherwise the two
    cycles through `s` give paths `b1 ⇝ a2` and `b2 ⇝ a1` in `F`, which with `a1 → b1` and
    `a2 → b2` close a walk in `F`, and a closed walk contains a cycle. Iterating over the 16 link
    vertices (none of whose `a_i` is a link vertex), every acyclic set is at most as large as an
    acyclic set containing all link vertices. The hypotheses are a Boolean check over the arc
    list (`linksOkB`, kernel-evaluated).
  - **Count.** With all link vertices kept, 12 listed directed cycles (the cycles `C_v` of the
    coating) have pairwise disjoint non-link parts. Each must lose a vertex, so at most
    56 − 12 = 44 vertices remain. This is the checker `chkG` of the planar-fvs-lp-gap proof, with
    its soundness proof generalised from forests to any property; here it closes at its first
    node.
- **Planarity.** An integer straight-line drawing (computed with networkx by the generator),
  checked arc pair by arc pair (`planar_of_drawing`).
- **Digirth ≥ g** (`girthOk`): bit-mask reachability; no vertex returns to itself in
  `1, …, g−1` steps. A listed cycle of length `g` shows the digirth is exactly `g`.
- **A maximum acyclic set** (44 vertices) is certified by a topological order
  (`acyclic_of_order`).
- **Equality graphs** (DPV Application 46, coatings of `C_4`, `n = 4g − 4`).
  - The same link argument bounds acyclic sets by `n − 4`, so `χ* ≥ χ_f ≥ (g−1)/(g−2)`.
  - The colouring in the JSON file has `g − 1` classes, each an FVS: the complement of each class
    has a topological order.
  - A partition into `g − 1` FVSs is an acyclic `(g−1, g−2)`-colouring
    (`isAcyclicColouring_of_classes`): a window of `g − 2` consecutive colours misses one class.
    So `χ* ≤ (g−1)/(g−2)`. (This direction of the Hochstättler–Steiner /
    Millani–Steiner–Wiederrecht equivalence is proved directly; the other is not needed.)
- **Kernel cost.** All data checks are `decide +kernel`. Arc lists are `List (ℕ × ℕ)`: under
  Mathlib, the kernel decided membership in a `List (Fin n × Fin n)` much more slowly (38 s and
  11 GB against 6 s for the same check). The link check is a plain Boolean with a soundness lemma.

## Data

| Name | JSON | n | m | g | acyclic sets ≤ | result |
|---|---|---|---|---|---|---|
| `H1` | `../witnesses/H1-g6.json` | 56 | 104 | 6 | 44 | `χ* ≥ 14/11 > 5/4` |
| `H1g7` | `../witnesses/H1-g7.json` | 68 | 116 | 7 | 56 | `χ* ≥ 17/14 > 6/5` |
| `H1g8` | `../witnesses/H1-g8.json` | 80 | 128 | 8 | 68 | `χ* ≥ 20/17 > 7/6` |
| `E4`..`E10` | `../witnesses/C4coat-g<g>.json` | 4g−4 | 4g+8 | g | 4g−8 | `χ* = χ_f = (g−1)/(g−2)` |

- `HsLean/<Name>Data.lean` is generated by `gen/gen_data.py`. The source JSON's sha256 is in the
  header, and the arc list (and, for `E<g>`, the colouring) is copied verbatim.
- `gen/check_data.py` (standard library only) re-parses the Lean files independently and compares
  them with the JSON files: the sha256, the arcs in order, `n`, and the colouring.
- All other data is certificate data that the kernel re-checks: masks, links, cycles, the
  drawing, topological orders.
- `HsLean/<Name>.lean` is generated by `gen/gen_proofs.py` from one fixed template.
- `gen/allcycles.py`, `bb.py`, `bbc.cpp`, `bbx.cpp`, `grow.py`, `links.py` and `mkcyc.py` are the
  tools of the failed first approach (milestone M1 in `LOG.md`), kept for reproducibility. The
  proof does not use them.

## Build

Needs [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in
`lean-toolchain`, Lean v4.29.1). From this directory:

```sh
lake exe cache get    # downloads prebuilt Mathlib v4.29.1 (a few GB)
lake build            # about 70 s with 8 threads once Mathlib is downloaded
```

The build prints the `#print axioms` output of `HsLean/Axioms.lean`; every theorem should depend
only on `[propext, Classical.choice, Quot.sound]`.

- **Time and memory.** A clean build of this directory, with Mathlib already downloaded and
  `LEAN_NUM_THREADS=8`, took 67 to 71 s wall; the largest single Lean process peaked at about
  9 GB (8.9 GB). `H1g8.lean` is the slowest file (about 43 s). Set `LEAN_NUM_THREADS` to use fewer
  threads.
- **Stack.** The kernel evaluation is deeply recursive; the lakefile passes `--tstack=4000000`.
  If a build fails with a stack overflow on Linux or macOS, run `ulimit -s unlimited` first.
- It was built and tested on Linux (WSL) only.

Negative controls (after a build, from this directory; about 7 s and 7 GB). Each corrupted
certificate is rejected by the kernel; see the file for the list:

```sh
lake env lean --tstack=4000000 dev/NegControls.lean
```

Regenerating the data, from this directory (`gen_data.py` needs networkx for the drawing;
everything else is standard library):

```sh
python -I gen/gen_data.py ../witnesses/H1-g6.json H1 viol HsLean/H1Data.lean
python -I gen/gen_data.py ../witnesses/C4coat-g4.json E4 eq HsLean/E4Data.lean
python -I gen/gen_proofs.py H1 viol 56 6 44        # Name kind n g alpha
python -I gen/gen_proofs.py E4 eq 12 4 8
python -I gen/check_data.py
```

## Caveats

- **The proof is about the JSON arc lists.** That `H1-g6.json` is DPV's `H_1` rests on our
  rebuild from their Fig. 22 (`../witnesses/README.md`). The refutation does not depend on it: the
  Lean statement is about this explicit digraph, whatever its origin.
- **Independent checks of the same files.** `H1-g6.json` and the seven equality graphs are also
  certified by both blind verifiers. For `H1-g7.json` and `H1-g8.json`, verifier A did not finish
  (stopped after more than 40 minutes), so they rest on verifier B, `../check.py` and this proof.
- **The trusted base** is Lean's kernel, including its GMP-accelerated `Nat` operations used by
  `decide +kernel`. No compiler is trusted (no `native_decide`).
- **The p = 1 reading** of HS Def. 5 in `starChromaticReal` (above). The discrete form, which
  carries the main refutation, is unaffected.
- **Equality.** `HSEqualityAt` is formalised with digirth exactly `g`, as HS ask ("of digirth
  g"). The colourings come from a SAT search and are certified here by the kernel.
- **Review.** One proof, one author (Claude Opus 5.5). It was rebuilt from scratch twice, the
  second time from this directory, with the same axioms. It has not been refereed by a second
  model.
