# Hochstättler–Steiner's planar star dichromatic conjecture is false for every digirth g ≥ 6

W. Hochstättler and R. Steiner, *The star dichromatic number*,
[arXiv:1809.00142](https://arxiv.org/abs/1809.00142) (v3, 27 Apr 2019), **Conjecture 2**
(Conjecture 25 in the published version, Discuss. Math. Graph Theory 42(1) (2022) 277–298,
[doi:10.7151/dmgt.2261](https://doi.org/10.7151/dmgt.2261)):

> "For every planar digraph D of digirth at least g ≥ 3, we have χ*(D) ≤ (g−1)/(g−2)."

and their open question in §5:

> "For any g ≥ 4, is there a planar digraph of digirth g with χ*(D) = (g−1)/(g−2)?"

(They add that they know no example attaining equality for g ≥ 4.) We use the numbering of
arXiv v3 throughout; in the journal version, Theorem 5 is Theorem 10 and Lemma 1 is Lemma 12.

**Result 1. Conjecture 2 is false for every g ≥ 6.**
- **g = 6:** the 56-vertex planar digraph H_1 of Dreyer, Pinlou and Valicov has digirth 6 and
  χ*(H_1) ≥ χ_f(H_1) ≥ 14/11 > 5/4. These are lower bounds; we do not claim 14/11 is the exact
  value.
- **g = 7, 8:** their shifted versions of H_1 give ≥ 17/14 > 6/5 and ≥ 20/17 > 7/6.
- **What is machine-checked:** g = 6, 7, 8 (explicit witnesses, exact checkers, Lean).
- **Every g ≥ 6:** follows from DPV's Theorems 40 and 48, which we use as published and have not
  formalised. See the Corollary below.

**Result 2. Hochstättler–Steiner's own §5 question has answer yes for 4 ≤ g ≤ 10.**
Dreyer–Pinlou–Valicov's g-coating of the 4-cycle has digirth g and χ* = χ_f = (g−1)/(g−2).

Both results are checked by a stand-alone exact checker, by two exact verifiers written blind to
each other, and by a Lean 4 + Mathlib proof (details and one exception below).

## Credit

**The constructions and the hard work are not ours.** Both families of digraphs, and the bounds
on their feedback vertex sets, are due to **S. Dreyer, A. Pinlou and P. Valicov**, *Feedback vertex
sets of planar digraphs with fixed digirth*, [arXiv:2605.12279](https://arxiv.org/abs/2605.12279)
(v2, 13 Jul 2026): H_1 is from their Theorem 51(i) (§3.4.1, Fig. 22), the shifts from their
Theorem 48, and the coatings of C_4 from their Application 46. Their paper is about feedback
vertex sets and does not mention the star or fractional dichromatic numbers.

**The tools connecting them to the conjecture are Hochstättler and Steiner's** (χ_f ≤ χ*, their
Theorem 5; χ_f ≥ |V|/α, their Lemma 1; the discrete form of χ*, their Definition 4 and
Proposition 4), with the reformulation "χ* ≤ (g−1)/(g−2) iff the vertices split into g − 1
feedback vertex sets" stated by Hochstättler–Steiner after Conjecture 2 and derived explicitly by
Millani, Steiner and Wiederrecht (*Colouring non-even digraphs*, Electron. J. Combin. 29(4)
(2022), Proposition 30(ii); arXiv:1903.02872, Proposition 4.6(ii)).

Our contribution is only to notice the two consequences, to rebuild the digraphs from the paper,
and to check and formalise the results.

## Definitions

All digraphs are finite. Hochstättler–Steiner allow parallel and anti-parallel arcs but no loops;
with digirth ≥ 3 there are no anti-parallel pairs, and parallel arcs never change which vertex
sets are acyclic, so nothing below depends on that choice. Our witnesses are simple.

- **Planar digraph:** the underlying undirected graph is planar.
- **Digirth:** the length of a shortest directed cycle.
- **Acyclic set:** a vertex set S such that D[S] has no directed cycle; α(D) is the largest size
  of one. A **feedback vertex set (FVS)** is a set meeting every directed cycle, i.e. the
  complement of an acyclic set, so the minimum FVS has size fvs(D) = n − α(D).
- **Fractional dichromatic number** (HS Def. 7(B)): χ_f(D) = min Σ_A x_A over x ≥ 0 on acyclic
  sets A with Σ_{A ∋ v} x_A ≥ 1 for every vertex v. Putting y = 1/α on every vertex gives a
  feasible dual, so χ_f(D) ≥ n/α(D) (HS Lemma 1).
- **Star dichromatic number** (HS Def. 4 and Prop. 4): an *acyclic (k, d)-colouring*
  (k ≥ d ≥ 1) is a map c : V → ℤ_k such that, for every i, the vertices with colours in the cyclic
  window {i, i+1, …, i+d−1} induce an acyclic subdigraph. Then
  χ*(D) = min { k/d : D has an acyclic (k, d)-colouring }. HS define χ* through colourings with
  real colours on a circle (Def. 6) and prove that it equals this minimum. Their Theorem 5 gives
  χ_f(D) ≤ χ*(D).

## The proofs

**Result 1.** Let D = H_1 (file `witnesses/H1-g6.json`): 56 vertices, 104 arcs, planar, digirth
6. Its largest acyclic set has 44 vertices, i.e. fvs = 12 (DPV's Theorem 40; checked exactly
below and proved in Lean). Hence

  χ*(D) ≥ χ_f(D) ≥ 56/44 = 14/11 > 5/4 = (6−1)/(6−2),   since 14·4 = 56 > 55 = 5·11.

The same argument with the shifted coatings (`H1-g7.json`, `H1-g8.json`; again fvs = 12) gives

| g | n | α | χ* ≥ χ_f ≥ n/α | (g−1)/(g−2) | why strict |
|---|---|---|---|---|---|
| 6 | 56 | 44 | 14/11 ≈ 1.2727 | 5/4 = 1.25 | 56 > 55 |
| 7 | 68 | 56 | 17/14 ≈ 1.2143 | 6/5 = 1.2 | 85 > 84 |
| 8 | 80 | 68 | 20/17 ≈ 1.1765 | 7/6 ≈ 1.1667 | 120 > 119 |

**Result 2.** Let D be the g-coating of C_4 (`witnesses/C4coat-g<g>.json`, 4 ≤ g ≤ 10):
n = 4g − 4 vertices, planar, digirth exactly g, and α(D) = n − 4 (fvs = 4). So

  χ*(D) ≥ χ_f(D) ≥ (4g−4)/(4g−8) = (g−1)/(g−2).

For the upper bound, each file gives a colouring c : V → ℤ_{g−1} in which every colour class is
an FVS. In ℤ_{g−1} a window of g − 2 consecutive colours is everything except one colour i, and
its preimage is V minus the class of i, which is acyclic because that class is an FVS. So c is an
acyclic (g−1, g−2)-colouring and χ*(D) ≤ (g−1)/(g−2). Hence χ*(D) = χ_f(D) = (g−1)/(g−2).

**Corollary (every g ≥ 6; relies on DPV's published Theorems 40 and 48, not formalised here).**
- **The digraphs:** DPV's Theorem 48 shifts H_1 to a (6 + r)-coating of digirth 6 + r for every
  r ≥ 0, with 56 + 12r vertices and, by their Theorem 40, still fvs = 12. So for every g ≥ 6
  there is a planar digraph D_g of digirth g with n = 12g − 16.
- **The bound:**
  χ*(D_g) ≥ χ_f(D_g) ≥ (12g−16)/(12g−28) = (3g−4)/(3g−7), and
  (3g−4)/(3g−7) − (g−1)/(g−2) = 1/((3g−7)(g−2)) > 0.
- **Conclusion:** Conjecture 2 fails for every g ≥ 6.
- **Scope:** g = 6, 7, 8 are checked explicitly and in Lean; for g ≥ 9 the statement rests on
  DPV's theorems.
- **Other families:** by arithmetic on their stated formulas, DPV's other families (their
  Theorem 9) also have fvs > n/(g − 1), hence χ_f > (g−1)/(g−2), for every g ≥ 6.
- **Thanks:** an outside reader who independently re-checked all ten graphs pointed out that
  this deserves to be stated as a corollary.

## The witnesses

| File | g | n | m | digirth | α | fvs | n/α | (g−1)/(g−2) | |
|---|---|---|---|---|---|---|---|---|---|
| `H1-g6.json` | 6 | 56 | 104 | 6 | 44 | 12 | 14/11 | 5/4 | > |
| `H1-g7.json` | 7 | 68 | 116 | 7 | 56 | 12 | 17/14 | 6/5 | > |
| `H1-g8.json` | 8 | 80 | 128 | 8 | 68 | 12 | 20/17 | 7/6 | > |
| `C4coat-g4.json` | 4 | 12 | 24 | 4 | 8 | 4 | 3/2 | 3/2 | = |
| `C4coat-g5.json` | 5 | 16 | 28 | 5 | 12 | 4 | 4/3 | 4/3 | = |
| `C4coat-g6.json` | 6 | 20 | 32 | 6 | 16 | 4 | 5/4 | 5/4 | = |
| `C4coat-g7.json` | 7 | 24 | 36 | 7 | 20 | 4 | 6/5 | 6/5 | = |
| `C4coat-g8.json` | 8 | 28 | 40 | 8 | 24 | 4 | 7/6 | 7/6 | = |
| `C4coat-g9.json` | 9 | 32 | 44 | 9 | 28 | 4 | 8/7 | 8/7 | = |
| `C4coat-g10.json` | 10 | 36 | 48 | 10 | 32 | 4 | 9/8 | 9/8 | = |

All files are in [`witnesses/`](witnesses/), with a plane embedding of each and `SHA256SUMS`. The
formats, and how H_1 was rebuilt from DPV's Fig. 22 and checked against their Observation 52, are
in [`witnesses/README.md`](witnesses/README.md); `python witnesses/rebuild.py` rebuilds all ten
digraphs from DPV's definitions and compares them with the files.

## Check it yourself

Python 3.8 or newer, standard library only, about 40 seconds:

```sh
python check.py
```

It runs a self-test, then checks every witness: simplicity; planarity (face tracing of the stored
rotation system, V − E + F = 2); the digirth, by BFS from every vertex; α(D) exactly, by a branch
and bound over acyclic sets with a cycle-packing bound, whose answer is re-checked by a
topological sort (and, for n ≤ 24, by brute force); the ratio n/α against (g−1)/(g−2); and, for the
equality graphs, that the colouring is an acyclic (g−1, g−2)-colouring. The self-test compares the
branch and bound with brute force over all subsets on 7 hand-checked digraphs and 2000 random
ones with n ≤ 14, and checks that Euler's formula rejects bad rotations. Abridged output:

```
self-test     B&B = brute force = hand value on 7 named digraphs; B&B = brute force on 2000 random digraphs with n <= 14, three cycle lists each (2.2 s)

== witnesses/H1-g6.json
   sha256        8d6676fee28aaa538f64c4704298e324530cf3e6be16ed042c6f10aecf4ef3fb
   sha256        matches SHA256SUMS
   digraph       n = 56, m = 104, simple (no loops, repeated arcs or 2-cycles)
   planar        yes: rotation system, V - E + F = 56 - 104 + 50 = 2 (1 component; face lengths [3, 6, 8])
   digirth       6 (BFS from every vertex; a shortest cycle: [0, 33, 12, 34, 3, 32])   >= g = 6
   alpha(D)      44   largest acyclic set, by branch and bound (55979 nodes, 2456 cycles of length <= 18, 7.9 s); fvs(D) = 12
   chi_f >=      n / alpha = 56/44 = 14/11 = 1.272727   threshold (g-1)/(g-2) = 5/4 = 1.250000
   verdict       chi*(D) >= chi_f(D) >= 14/11 > 5/4: REFUTES Hochstaettler-Steiner Conjecture 2 for g = 6
...
== witnesses/C4coat-g4.json
   ...
   alpha(D)      8   largest acyclic set, by branch and bound (17 nodes, 84 cycles of length <= 12, 0.0 s); fvs(D) = 4
   brute force   alpha(D) = 8 confirmed: no acyclic set among all subsets of size > 8, and one of size 8 (0.0 s)
   chi_f >=      n / alpha = 12/8 = 3/2 = 1.500000   threshold (g-1)/(g-2) = 3/2 = 1.500000
   colouring     acyclic (3,2)-colouring: each of the 3 windows of 2 consecutive colours induces an acyclic subdigraph, i.e. each colour class is an FVS (class sizes [4, 4, 4])
   verdict       3/2 <= chi_f(D) <= chi*(D) <= 3/2: chi*(D) = chi_f(D) = (g-1)/(g-2) for digirth 4 = g
...
ALL OK: 10 witness(es) checked in 38 s
```

`sha256sum -c SHA256SUMS` in `witnesses/` checks the witness files.

## How it was verified

| Check | Method | H1-g6 | H1-g7, H1-g8 | C4coat-g4..g10 |
|---|---|---|---|---|
| [`check.py`](check.py) | rotation system + Euler; BFS digirth; branch and bound over acyclic sets with safe reduction rules and a cycle-packing bound, cross-checked against brute force | α = 44, 14/11 > 5/4 | α = 56, 68: 17/14 > 6/5, 20/17 > 7/6 | α = n − 4, ratio = threshold, colouring valid |
| [`verifier-a/`](verifier-a/) (Claude Opus 5.5) | Demoucron–Malgrange–Pertuiset planarity certified by a rotation system; max acyclic set by a tree-decomposition DP *and* a branch and bound, which must agree | VIOLATED, 14/11 (8 min) | **did not finish** (stopped after > 40 min, twice) | NOT_VIOLATED, ratio = threshold |
| [`verifier-b/`](verifier-b/) (GPT-6.2 Astra, via the Codex CLI) | its own embedding search with an Euler check; max acyclic set by cycle-constraint generation with an exact hitting-set solver | VIOLATED, 14/11 | VIOLATED, 17/14 and 20/17 | NOT_VIOLATED, ratio = threshold |
| [`lean/`](lean/) (Lean 4 + Mathlib) | full formal proof, below | ✓ | ✓ | ✓ (χ* = (g−1)/(g−2)) |

- **Coverage.** H1-g6 and the seven equality graphs are certified by both verifiers, `check.py`
  and Lean. (For the equality graphs the verifiers certify planarity, digirth and α = n − 4,
  i.e. the lower bound; the colourings behind the upper bound are checked by `check.py` and
  Lean.) For H1-g7 and H1-g8, verifier A did not finish, so these two rest on verifier B,
  `check.py` and the Lean proof.
- **The two verifiers** are exact, standard-library Python, written blind to each other by
  different model families, against a specification frozen before any search. Where both ran they
  agree on every exact field (`status`, `n`, `m`, `simple`, `planar`, `digirth`, `total`,
  `max_acyclic`, `ratio`, `threshold`). For the equality graphs their verdict NOT_VIOLATED is the
  expected one: the ratio equals the threshold. To replay them:

  ```sh
  python run_verifiers.py          # the fast runs (a few seconds) plus checks of all recorded outputs
  python run_verifiers.py --all    # also re-runs the slow ones (about 13 minutes)
  ```

  It checks the expected values in every output, re-checks each returned maximum acyclic set, and
  compares A with B and each run with the recorded output in `verifier-*/outputs/`. Verifier B
  takes about 1.7 minutes (104 s) on each H1 file, verifier A about 8 minutes on H1-g6.
- **`check.py`** is a third, independent program (written after the verifiers, without reusing
  their code). Its branch and bound uses two reduction rules worth noting: a vertex whose only
  in-neighbour (or only out-neighbour) among the undecided and kept vertices is undecided can be
  kept, and a cycle-packing bound in which each vertex may be used twice (counting half).
- **Lean** ([`lean/`](lean/), Lean 4 v4.29.1, Mathlib v4.29.1):
  - `HsLean.hs_conjecture2_false : ¬ HSConjecture2`, from `hs_conjecture2_at6_false`;
  - `hs_conjecture2_at7_false`, `hs_conjecture2_at8_false`, and the real form
    (`hs_conjecture2_real_false`, χ* as in HS Definition 6) and HS's colouring form
    (`hs_conjecture2_colour_at6_false`);
  - `H1_witness`: H_1 is planar, has digirth exactly 6, every acyclic set has at most 44 of its
    56 vertices (one has 44), and 14/11 ≤ χ_f(H_1) ≤ χ*(H_1), 5/4 < 14/11;
  - `hs_equality : ∀ g, 4 ≤ g → g ≤ 10 → HSEqualityAt g` (a planar digraph of digirth exactly g
    with χ* = (g−1)/(g−2)), and `hs_equality_real`;
  - general results: `fracDichromatic_le_starChromatic` (HS Theorem 5) and `starChromaticReal_eq`
    (HS Proposition 4: the circular and discrete definitions of χ* agree).

  Each depends only on `[propext, Classical.choice, Quot.sound]`; there is no `sorry` and no
  `native_decide`. The bound α ≤ 44 formalises DPV's own exchange argument (their Lemma 35 and
  Corollary 36) rather than a search. One modelling note: HS's Definition 5 is degenerate at
  p = 1 (an interval of length 1 does not exist on a circle of length 1); the Lean real form
  reads it as the circle minus a point. This affects only the real form; the discrete form
  carries the main refutation. Definitions and choices: [`lean/README.md`](lean/README.md). To
  build:

  ```sh
  cd lean && lake exe cache get && lake build    # about 70 s on 8 threads, peak about 9 GB RAM
  ```

## What remains open

- **g = 3** is Neumann-Lara's conjecture that every oriented planar graph has dichromatic number at
  most 2 (χ* ≤ 2 is the same as an acyclic (2,1)-colouring). It is open.
- **g = 4 and g = 5** (thresholds 3/2 and 4/3) are open. Result 2 shows the bound would be tight
  there. Our own searches (local search, beam search and gluing constructions over planar
  digraphs of digirth 4 and 5, with exact χ_f on the best candidates) found nothing above the
  thresholds: the largest values found were exactly 3/2 and 4/3. The integral form (a partition
  into g − 1 FVSs) held on about 150,000 random planar digraphs. This is evidence, not proof.
- **g ≥ 9** is not machine-checked here; it follows from DPV's Theorems 40 and 48 (Corollary
  above).
- **Equality for g ≥ 11** is not checked here. By DPV (Application 46 with their Theorem 40), the
  g-coating of C_4 has digirth g and fvs = 4 = n/(g − 1) for every g ≥ 4, so only a partition
  into g − 1 FVSs would be needed; we have not looked for one beyond g = 10.
- Hochstättler–Steiner also prove χ_f ≤ g/(g − 5) for g ≥ 6 (their Theorem 13). The true
  maximum of χ* (or χ_f) over planar digraphs of digirth g ≥ 6 is not known.

## Novelty

As of **2026-12-06** we have **not found either result in print**. Dreyer–Pinlou–Valicov do not
cite Hochstättler–Steiner or Millani–Steiner–Wiederrecht and never mention dichromatic numbers,
colourings or partitions into FVSs; for g = 4, 5 they state fvs = n/(g − 1) only as a bound on
fvs. The works we found that cite Hochstättler–Steiner (Hochstättler–Schröder–Steiner, DMTCS
2020; Millani–Steiner–Wiederrecht, EJC 2022) restate Conjecture 2 as open, and the 2026 thesis of
G. Puig i Surroca, which discusses the star dichromatic number, does not mention it. We found no
entry for it on Left to Solve or in formal-conjectures. Hochstättler and Steiner themselves wrote
that they knew no example attaining equality for g ≥ 4. Citation indexes lag new preprints, so
please tell us if we missed a source.

## Related

- [github.com/jackylee0424/planar-fvs-lp-gap](https://github.com/jackylee0424/planar-fvs-lp-gap):
  the FVS part of Goemans–Williamson's planar conjecture (ρ_FVS = 3/2) is false, from an
  Albertson–Berman counterexample. The Lean checker `chkG` and the planarity lemmas used here come
  from that proof.
- [github.com/jackylee0424/fractional-arboricity](https://github.com/jackylee0424/fractional-arboricity):
  a counterexample to the Bonamy–Kardoš–Kelly–Postle conjecture on the fractional
  vertex-arboricity of triangle-free planar graphs.

## Provenance

The work was done by AI agents, Claude Opus 5.5 (Anthropic) and GPT-6.2 Astra (OpenAI, via the
Codex CLI), directed and checked by the repository author.

- **Noticing the consequences, the source and novelty checks, rebuilding the digraphs from DPV's
  paper, the searches, verifier A, `check.py` and the Lean proof:** Claude Opus 5.5 agents.
- **Verifier B:** GPT-6.2 Astra, written without seeing verifier A or the search code.
- **Logs:** [`lean/LOG.md`](lean/LOG.md), [`verifier-a/LOG.md`](verifier-a/LOG.md),
  [`verifier-b/LOG.md`](verifier-b/LOG.md).

## Layout

```
SPEC.md             the specification the verifiers were written to, frozen before any search
                    (verbatim from our research repository; it also covers a Goemans-Williamson
                    target that is not treated here)
check.py            stand-alone exact checker (stdlib only), with a self-test
run_verifiers.py    replays verifiers A and B and compares with their recorded outputs
witnesses/          the ten digraphs (JSON), their plane embeddings, SHA256SUMS,
                    rebuild.py (rebuilds them from DPV's definitions) and README.md
verifier-a/         verifier A (Claude Opus 5.5): verify.py, controls, tests, LOG.md, outputs/
verifier-b/         verifier B (GPT-6.2 Astra): verify.py, controls, LOG.md, outputs/
lean/               Lean 4 + Mathlib proof; gen/ holds the generators of its certificate data
```
