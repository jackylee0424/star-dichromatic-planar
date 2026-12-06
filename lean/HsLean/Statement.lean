import Mathlib

/-!
# Hochstättler–Steiner, Conjecture 2 (the star dichromatic number of planar digraphs)

Source: W. Hochstättler, R. Steiner, *The star dichromatic number*, arXiv:1809.00142 v3,
**Conjecture 2** (p. 12); published as Discuss. Math. Graph Theory 42(1) (2022) 277–298,
Conjecture 25, with identical wording:

> For every planar digraph D of digirth at least g ≥ 3, we have χ*(D) ≤ (g−1)/(g−2).

This file only contains definitions; it is meant to be audited on its own. The refutation is
`HsLean.hs_conjecture2_false` in `HsLean/Main.lean`.

* **Digraphs** are Mathlib's `Digraph V` (an arbitrary relation `Adj` on a finite type `V`).
  Hochstättler–Steiner (HS) allow parallel and anti-parallel arcs but no loops (p. 1). Parallel
  arcs never change which vertex sets are acyclic, so a relation loses nothing. Loops and
  anti-parallel pairs are directed cycles of length 1 and 2 below, so digirth `≥ g ≥ 3`
  excludes both.
* **Directed cycles** (`IsDirCycle D k w`): a closed directed walk `w 0 → w 1 → ⋯ → w k = w 0`
  of length `k ≥ 1` whose vertices `w 0, …, w (k-1)` are distinct ("directed cycles … are
  always considered without repeated vertices", HS p. 1). Its length is `k`.
* **Digirth `≥ g`** (`DigirthGE D g`): every directed cycle has length at least `g` (the digirth
  is the length of a shortest directed cycle).
* **Acyclic set** (`IsAcyclicSet D S`): no directed cycle has all its vertices in `S`, i.e. the
  subdigraph induced by `S` is acyclic.
* **Planar** (`IsPlanarDigraph D`): the underlying simple graph (`u ~ v` iff `u ≠ v` and there
  is an arc between them in some direction) has a straight-line plane drawing. A straight-line
  drawing is a plane drawing, so this implies planarity; by Fáry's theorem the two agree.
  (Copied from `lean/Bkkp/Statement.lean` of the fractional-arboricity repository.)
* **Star dichromatic number.** HS Definition 4: for `(k, d) ∈ ℕ²`, `k ≥ d`, an *acyclic
  `(k, d)`-colouring* is `c : V → ℤ_k` such that for every `i ∈ ℤ_k` the preimage of the cyclic
  interval `{i, i+1, …, i+d−1}` induces an acyclic subdigraph. HS Proposition 4:
  `χ*(D) = inf {k/d : D has an acyclic (k, d)-colouring}`. This is `starChromatic`, with
  `0 < d ≤ k` (as in the proof of their Theorem 5).
  HS's primary definition (Definition 6) uses real "acyclic `p`-colourings" `c : V → [0, p)`
  (every open interval of length 1 of the circle `ℝ/pℤ` has an acyclic preimage) and
  `χ*(D) = inf {p ≥ 1 : D has an acyclic p-colouring}`. This is `starChromaticReal`; the open
  interval of length 1 starting at `a` is `{y : 0 < (y − a) mod p < 1}`.
* **Fractional dichromatic number** (HS Definition 7(B)): `fracDichromatic D` is the optimum of
  the LP `min Σ_A x_A` over weights `x ≥ 0` on acyclic vertex sets `A` with `Σ_{A ∋ v} x_A ≥ 1`
  for every vertex `v`.
* **The conjecture** (`HSConjecture2`): for all `g ≥ 3` and every finite planar digraph `D` of
  digirth at least `g`, `χ*(D) ≤ (g−1)/(g−2)`. `HSConjecture2At g` is the statement for one
  `g`; `HSConjecture2Real` uses `starChromaticReal`. HS add "In other words, D admits a
  colouring with g−1 colours so that each directed cycle in D contains each colour at least
  once"; that form is `HSConjecture2ColourAt`.
-/

namespace HsLean

open Finset

variable {V : Type*}

/-! ### Planarity (as in `lean/Bkkp/Statement.lean` of the fractional-arboricity repository) -/

/-- `p` is a straight-line plane drawing of `G`: injective on vertices, no vertex on the
segment of an edge not containing it, and segments of different edges meet only in common
endpoints. -/
def IsPlaneDrawing (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
  (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y})

/-- `G` is planar: it has a straight-line plane drawing (equivalent to planarity for finite
simple graphs by Fáry's theorem). -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p

/-- The underlying simple graph of a digraph: `u ~ v` iff `u ≠ v` and `u → v` or `v → u`. -/
def underlying (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A digraph is planar iff its underlying graph is. -/
def IsPlanarDigraph (D : Digraph V) : Prop :=
  IsPlanar (underlying D)

/-! ### Directed cycles, digirth, acyclic sets -/

/-- `w 0 → w 1 → ⋯ → w k = w 0` is a directed cycle of length `k ≥ 1`: consecutive vertices
are joined by arcs, it is closed, and `w 0, …, w (k-1)` are distinct. -/
def IsDirCycle (D : Digraph V) (k : ℕ) (w : ℕ → V) : Prop :=
  0 < k ∧ (∀ i < k, D.Adj (w i) (w (i + 1))) ∧ w k = w 0 ∧ Set.InjOn w (Set.Iio k)

/-- Every directed cycle of `D` has length at least `g` (digirth `≥ g`). -/
def DigirthGE (D : Digraph V) (g : ℕ) : Prop :=
  ∀ k w, IsDirCycle D k w → g ≤ k

/-- `S` induces an acyclic subdigraph: every directed cycle has a vertex outside `S`. -/
def IsAcyclicSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ k w, IsDirCycle D k w → ∃ i < k, w i ∉ S

/-! ### The star dichromatic number -/

/-- An acyclic `(k, d)`-colouring (HS Definition 4): for every `i ∈ ℤ_k`, the vertices whose
colour lies in the cyclic interval `{i, i+1, …, i+d−1}` induce an acyclic subdigraph. -/
def IsAcyclicColouring (D : Digraph V) (k d : ℕ) (c : V → ZMod k) : Prop :=
  ∀ i : ZMod k, IsAcyclicSet D {v | ∃ j : ℕ, j < d ∧ c v = i + j}

/-- The star dichromatic number `χ*(D) = inf {k/d : 0 < d ≤ k, D has an acyclic
(k, d)-colouring}` (HS Proposition 4). -/
noncomputable def starChromatic (D : Digraph V) : ℝ :=
  sInf {r : ℝ | ∃ k d : ℕ, 0 < d ∧ d ≤ k ∧ (∃ c : V → ZMod k, IsAcyclicColouring D k d c) ∧
    r = (k : ℝ) / d}

/-- `y mod p`, in `[0, p)` for `p > 0`. -/
noncomputable def rmod (y p : ℝ) : ℝ :=
  y - ⌊y / p⌋ * p

/-- An acyclic `p`-colouring (HS Definition 6): colours in `[0, p)`, and for every `a ∈ [0, p)`
the vertices whose colour lies in the open interval of length 1 of `ℝ/pℤ` starting at `a`
induce an acyclic subdigraph. -/
def IsAcyclicPColouring (D : Digraph V) (p : ℝ) (c : V → ℝ) : Prop :=
  (∀ v, 0 ≤ c v ∧ c v < p) ∧
  ∀ a : ℝ, 0 ≤ a → a < p →
    IsAcyclicSet D {v | 0 < rmod (c v - a) p ∧ rmod (c v - a) p < 1}

/-- The star dichromatic number per HS Definition 6:
`χ*(D) = inf {p ≥ 1 : D has an acyclic p-colouring}`. -/
noncomputable def starChromaticReal (D : Digraph V) : ℝ :=
  sInf {p : ℝ | 1 ≤ p ∧ ∃ c : V → ℝ, IsAcyclicPColouring D p c}

/-! ### The fractional dichromatic number -/

/-- `χ_f(D)` (HS Definition 7(B)): the minimum of `Σ_A x_A` over `x ≥ 0` supported on acyclic
vertex sets with `Σ_{A ∋ v} x_A ≥ 1` for every vertex `v`. -/
noncomputable def fracDichromatic [Fintype V] [DecidableEq V] (D : Digraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : Finset V → ℝ, (∀ A, 0 ≤ x A) ∧ (∀ A, x A ≠ 0 → IsAcyclicSet D A) ∧
    (∀ v, 1 ≤ ∑ A ∈ univ.filter (fun A => v ∈ A), x A) ∧ r = ∑ A, x A}

/-! ### The conjecture -/

/-- **Hochstättler–Steiner, Conjecture 2, for one value of `g`**: every finite planar digraph of
digirth at least `g` has `χ*(D) ≤ (g−1)/(g−2)`. -/
def HSConjecture2At (g : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V), IsPlanarDigraph D → DigirthGE D g →
    starChromatic D ≤ ((g : ℝ) - 1) / ((g : ℝ) - 2)

/-- **Hochstättler–Steiner, Conjecture 2**: the statement for every `g ≥ 3`. -/
def HSConjecture2 : Prop :=
  ∀ g : ℕ, 3 ≤ g → HSConjecture2At g

/-- Conjecture 2 for one `g`, with `χ*` as in HS Definition 6. -/
def HSConjecture2RealAt (g : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V), IsPlanarDigraph D → DigirthGE D g →
    starChromaticReal D ≤ ((g : ℝ) - 1) / ((g : ℝ) - 2)

/-- Conjecture 2 with `χ*` as in HS Definition 6. -/
def HSConjecture2Real : Prop :=
  ∀ g : ℕ, 3 ≤ g → HSConjecture2RealAt g

/-- HS's reformulation of Conjecture 2: a colouring with `g − 1` colours such that every
directed cycle contains every colour. -/
def HSConjecture2ColourAt (g : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V), IsPlanarDigraph D → DigirthGE D g →
    ∃ c : V → Fin (g - 1), ∀ k w, IsDirCycle D k w → ∀ j : Fin (g - 1), ∃ i < k, c (w i) = j

/-- HS's open problem (§5, p. 16): "For any g ≥ 4, is there a planar digraph of digirth g with
χ*(D) = (g−1)/(g−2)?" `HSEqualityAt g` says yes for this `g`: some finite planar digraph has
digirth exactly `g` (all directed cycles have length `≥ g`, and one has length `g`) and
`χ*(D) = (g−1)/(g−2)`. -/
def HSEqualityAt (g : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Digraph V), IsPlanarDigraph D ∧
    DigirthGE D g ∧ (∃ w, IsDirCycle D g w) ∧ starChromatic D = ((g : ℝ) - 1) / ((g : ℝ) - 2)

end HsLean
