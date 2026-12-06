import HsLean.Acyclic

/-!
# The star and fractional dichromatic numbers: general facts

* `fracDichromatic_le_of_colouring`, `fracDichromatic_le_starChromatic`:
  **Hochstättler–Steiner, Theorem 5 (first inequality), `χ_f(D) ≤ χ*(D)`**, for every finite
  loopless digraph, with HS's proof: an acyclic `(k, d)`-colouring gives the LP point
  `x_A = #{i : A = c⁻¹{i, …, i+d−1}} / d` of value `k/d`.
* `div_le_fracDichromatic`: weak LP duality with uniform weights (HS Lemma 1): if every acyclic
  set has at most `α` vertices, `χ_f(D) ≥ |V|/α`.
* `div_le_starChromatic`: the two together.
* `starChromatic_le_of_colouring`, `isAcyclicColouring_of_classes`: a colouring with `m + 1`
  colours whose colour classes are feedback vertex sets is an acyclic `(m+1, m)`-colouring, so
  `χ*(D) ≤ (m+1)/m` (HS's reformulation of Conjecture 2 implies its `χ*` form).
* `not_colourForm`: if every acyclic set has at most `α` vertices and `|V| < m (|V| − α)`, no
  colouring with `m` colours meets every directed cycle in every colour.
-/

namespace HsLean

open Finset

variable {V : Type*} {D : Digraph V}

/-- Without loops, a set with at most one vertex is acyclic. -/
theorem acyclic_of_subsingleton (hloop : ∀ v, ¬ D.Adj v v) {S : Set V} (hS : S.Subsingleton) :
    IsAcyclicSet D S := by
  intro k w ⟨hk, hadj, hcl, _⟩
  by_contra hno
  push Not at hno
  have h0 := hno 0 hk
  have h1 : w 1 ∈ S := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact hno 1 h
    · rw [show (1 : ℕ) = k by omega, hcl]; exact h0
  have := hadj 0 hk
  rw [Nat.zero_add, hS h1 h0] at this
  exact hloop _ this

/-- In `ℤ_k` with `d ≤ k`, every colour lies in at least `d` of the cyclic intervals
`{i, …, i+d−1}`. -/
theorem card_window_ge {k : ℕ} [NeZero k] (d : ℕ) (hdk : d ≤ k) (x : ZMod k) :
    d ≤ (univ.filter fun i : ZMod k => ∃ j : ℕ, j < d ∧ x = i + j).card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.range d)
    (t := univ.filter fun i : ZMod k => ∃ j : ℕ, j < d ∧ x = i + j)
    (fun j : ℕ => x - (j : ZMod k)) (fun j hj => by
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨j, hj, by ring⟩)
    (fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have h2 : (a : ZMod k) = b := by simpa using hab
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h3)
  simpa using h

/-- `χ_f` is bounded below by 0 (the set in its definition is). -/
theorem fracDichromatic_bdd [Fintype V] [DecidableEq V] :
    BddBelow {r : ℝ | ∃ x : Finset V → ℝ, (∀ A, 0 ≤ x A) ∧
      (∀ A, x A ≠ 0 → IsAcyclicSet D A) ∧
      (∀ v, 1 ≤ ∑ A ∈ univ.filter (fun A => v ∈ A), x A) ∧ r = ∑ A, x A} := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, hy0, -, -, rfl⟩
  exact Finset.sum_nonneg (fun A _ => hy0 A)

/-- **HS Theorem 5, pointwise**: an acyclic `(k, d)`-colouring with `0 < d ≤ k` gives
`χ_f(D) ≤ k/d`. -/
theorem fracDichromatic_le_of_colouring [Fintype V] [DecidableEq V] {k d : ℕ} (hd : 0 < d)
    (hdk : d ≤ k) {c : V → ZMod k} (hc : IsAcyclicColouring D k d c) :
    fracDichromatic D ≤ (k : ℝ) / d := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  set S : ZMod k → Finset V := fun i => univ.filter fun v => ∃ j : ℕ, j < d ∧ c v = i + j
    with hS
  set x : Finset V → ℝ := fun A => ((univ.filter fun i => S i = A).card : ℝ) / d with hx
  apply csInf_le fracDichromatic_bdd
  refine ⟨x, fun A => by positivity, ?_, ?_, ?_⟩
  · intro A hA
    have hne : (univ.filter fun i => S i = A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hA
      simp only [hx, h, Finset.card_empty, Nat.cast_zero, zero_div]
    obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_filter] at hi
    rw [← hi.2]
    refine (hc i).mono ?_
    intro v hv
    simpa [hS] using hv
  · intro v
    have hsum : ∑ A ∈ univ.filter (fun A => v ∈ A), x A =
        ((univ.filter fun i => v ∈ S i).card : ℝ) / d := by
      rw [hx, ← Finset.sum_div]
      congr 1
      rw [Finset.card_eq_sum_card_fiberwise (f := S) (t := univ.filter (fun A => v ∈ A))
        (fun i hi => by simpa using hi)]
      push_cast
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.mem_filter] at hA
      have e : ((univ.filter fun i => v ∈ S i).filter fun i => S i = A) =
          univ.filter fun i => S i = A := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro i _
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hA.2, h⟩⟩
      rw [e]
    rw [hsum, le_div_iff₀ (by exact_mod_cast hd), one_mul]
    have h := card_window_ge d hdk (c v)
    have e : (univ.filter fun i => v ∈ S i) =
        (univ.filter fun i : ZMod k => ∃ j : ℕ, j < d ∧ c v = i + j) := by
      ext i; simp [hS]
    rw [e]
    exact_mod_cast h
  · rw [hx, ← Finset.sum_div]
    congr 1
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod k)))
      (t := (univ : Finset (Finset V))) (f := S) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card] at this
    exact_mod_cast this

/-- Every finite loopless digraph has an acyclic `(|V|+1, 1)`-colouring (all colours
distinct). -/
theorem exists_colouring_of_loopless [Fintype V] (hloop : ∀ v, ¬ D.Adj v v) :
    ∃ k d : ℕ, 0 < d ∧ d ≤ k ∧ ∃ c : V → ZMod k, IsAcyclicColouring D k d c := by
  refine ⟨Fintype.card V + 1, 1, one_pos, by omega,
    fun v => ((Fintype.equivFin V v : ℕ) : ZMod (Fintype.card V + 1)), ?_⟩
  intro i
  apply acyclic_of_subsingleton hloop
  intro u hu v hv
  simp only [Set.mem_setOf_eq, Nat.lt_one_iff, exists_eq_left, Nat.cast_zero, add_zero]
    at hu hv
  have h2 := congrArg ZMod.val (hu.trans hv.symm)
  have hu' := (Fintype.equivFin V u).isLt
  have hv' := (Fintype.equivFin V v).isLt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h2
  exact (Fintype.equivFin V).injective (Fin.ext h2)

/-- **HS Theorem 5 (first inequality)**: `χ_f(D) ≤ χ*(D)` for every finite loopless digraph. -/
theorem fracDichromatic_le_starChromatic [Fintype V] [DecidableEq V]
    (hloop : ∀ v, ¬ D.Adj v v) : fracDichromatic D ≤ starChromatic D := by
  obtain ⟨k, d, hd, hdk, c, hc⟩ := exists_colouring_of_loopless hloop
  unfold starChromatic
  refine le_csInf ⟨(k : ℝ) / d, k, d, hd, hdk, ⟨c, hc⟩, rfl⟩ ?_
  rintro r ⟨k, d, hd, hdk, ⟨c, hc⟩, rfl⟩
  exact fracDichromatic_le_of_colouring hd hdk hc

/-- **Weak duality (HS Lemma 1)**: if every acyclic set has at most `α` vertices, then
`χ_f(D) ≥ |V|/α`. -/
theorem div_le_fracDichromatic [Fintype V] [DecidableEq V] (hloop : ∀ v, ¬ D.Adj v v)
    {α : ℕ} (hα : 0 < α) (hacyc : ∀ F : Finset V, IsAcyclicSet D (F : Set V) → F.card ≤ α) :
    (Fintype.card V : ℝ) / α ≤ fracDichromatic D := by
  unfold fracDichromatic
  apply le_csInf
  · refine ⟨_, fun A => if A.card = 1 then 1 else 0, ?_, ?_, ?_, rfl⟩
    · intro A; beta_reduce; split_ifs <;> norm_num
    · intro A hA
      beta_reduce at hA
      split_ifs at hA with h
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
        apply acyclic_of_subsingleton hloop
        simp
      · exact absurd rfl hA
    · intro v
      have := Finset.single_le_sum (f := fun A : Finset V => if A.card = 1 then (1 : ℝ) else 0)
        (s := univ.filter (fun A => v ∈ A)) (fun A _ => by beta_reduce; split_ifs <;> norm_num)
        (a := {v}) (by simp)
      simpa using this
  · rintro r ⟨x, hx0, hxa, hxc, rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hα)]
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, ∑ A ∈ univ.filter (fun A => v ∈ A), x A :=
          Finset.sum_le_sum (fun v _ => hxc v)
      _ = ∑ A : Finset V, ∑ _v ∈ A, x A := by
          rw [Finset.sum_comm' (t' := univ) (s' := fun A => A)]
          intro v A
          simp
      _ = ∑ A : Finset V, (A.card : ℝ) * x A := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A : Finset V, (α : ℝ) * x A := by
          apply Finset.sum_le_sum
          intro A _
          by_cases h : x A = 0
          · simp [h]
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hacyc A (hxa A h)) (hx0 A)
      _ = (∑ A, x A) * α := by rw [← Finset.mul_sum]; ring

/-- `χ*(D) ≥ |V|/α` when every acyclic set has at most `α` vertices. -/
theorem div_le_starChromatic [Fintype V] [DecidableEq V] (hloop : ∀ v, ¬ D.Adj v v)
    {α : ℕ} (hα : 0 < α) (hacyc : ∀ F : Finset V, IsAcyclicSet D (F : Set V) → F.card ≤ α) :
    (Fintype.card V : ℝ) / α ≤ starChromatic D :=
  (div_le_fracDichromatic hloop hα hacyc).trans (fracDichromatic_le_starChromatic hloop)

/-- An acyclic `(k, d)`-colouring with `0 < d ≤ k` gives `χ*(D) ≤ k/d`. -/
theorem starChromatic_le_of_colouring {k d : ℕ} (hd : 0 < d) (hdk : d ≤ k)
    {c : V → ZMod k} (hc : IsAcyclicColouring D k d c) : starChromatic D ≤ (k : ℝ) / d := by
  unfold starChromatic
  refine csInf_le ⟨0, ?_⟩ ⟨k, d, hd, hdk, ⟨c, hc⟩, rfl⟩
  rintro r ⟨k, d, -, -, -, rfl⟩
  positivity

/-- A colouring with `m + 1` colours whose colour classes are feedback vertex sets (their
complements are acyclic) is an acyclic `(m+1, m)`-colouring. -/
theorem isAcyclicColouring_of_classes {m : ℕ} (col : V → Fin (m + 1))
    (h : ∀ j : Fin (m + 1), IsAcyclicSet D {v | col v ≠ j}) :
    IsAcyclicColouring D (m + 1) m (fun v => ((col v : ℕ) : ZMod (m + 1))) := by
  intro i
  refine (h ⟨(i + (m : ZMod (m + 1))).val, ZMod.val_lt _⟩).mono ?_
  rintro v ⟨j, hj, hv⟩ hcol
  have hv' : ((col v : ℕ) : ZMod (m + 1)) = i + j := hv
  have e : ((col v : ℕ) : ZMod (m + 1)) = i + (m : ZMod (m + 1)) := by
    rw [hcol]
    exact ZMod.natCast_zmod_val (i + (m : ZMod (m + 1)))
  rw [e] at hv'
  have hv := hv'
  have h2 : ((m : ℕ) : ZMod (m + 1)) = (j : ZMod (m + 1)) := add_left_cancel hv
  have h3 := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h3
  omega

/-- If every acyclic set has at most `α` vertices and `|V| < m (|V| − α)`, there is no colouring
with `m` colours such that every directed cycle contains every colour. -/
theorem not_colourForm [Fintype V] [DecidableEq V] {m α : ℕ}
    (hacyc : ∀ F : Finset V, IsAcyclicSet D (F : Set V) → F.card ≤ α)
    (hbig : Fintype.card V < m * (Fintype.card V - α)) :
    ¬ ∃ c : V → Fin m, ∀ k w, IsDirCycle D k w → ∀ j, ∃ i < k, c (w i) = j := by
  rintro ⟨c, hc⟩
  -- each colour class has at least `|V| − α` vertices
  have hcls : ∀ j : Fin m, Fintype.card V - α ≤ (univ.filter fun v => c v = j).card := by
    intro j
    have hac : IsAcyclicSet D ((univ.filter fun v => ¬ c v = j : Finset V) : Set V) := by
      intro k w hw
      obtain ⟨i, hi, hij⟩ := hc k w hw j
      exact ⟨i, hi, by simp [hij]⟩
    have h1 := hacyc _ hac
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun v => c v = j)
    rw [Finset.card_univ] at h2
    omega
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
    (t := (univ : Finset (Fin m))) (f := c) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have : m * (Fintype.card V - α) ≤ Fintype.card V := by
    calc m * (Fintype.card V - α) = ∑ _j : Fin m, (Fintype.card V - α) := by simp
      _ ≤ ∑ j : Fin m, (univ.filter fun v => c v = j).card :=
          Finset.sum_le_sum (fun j _ => hcls j)
      _ = Fintype.card V := hsum.symm
  omega

end HsLean
