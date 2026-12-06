import HsLean.RealStar
import HsLean.H1
import HsLean.H1g7
import HsLean.H1g8
import HsLean.E4
import HsLean.E5
import HsLean.E6
import HsLean.E7
import HsLean.E8
import HsLean.E9
import HsLean.E10

/-!
# Hochstättler–Steiner Conjecture 2 is false (for g = 6, 7, 8); equality holds for g = 4, …, 10

* `hs_conjecture2_false : ¬ HSConjecture2`, from `hs_conjecture2_at6_false`. The witness is the
  digraph `H_1` of Dreyer–Pinlou–Valicov (arXiv:2605.12279, §3.4.1, Fig. 22; rebuilt in
  `witnesses/H1-g6.json`): planar, digirth 6, 56 vertices,
  every acyclic set has at most 44 vertices, so `χ*(H_1) ≥ χ_f(H_1) ≥ 56/44 = 14/11 > 5/4`.
* `hs_conjecture2_at7_false`, `hs_conjecture2_at8_false`: the same for DPV's shifted coatings
  (68 and 80 vertices, acyclic sets of at most 56 and 68 vertices: `17/14 > 6/5`, `20/17 > 7/6`).
* The real form (HS Definition 6) and HS's colouring reformulation are refuted too.
* `hs_equality`: HS's open question has a positive answer for `g = 4, …, 10` (DPV's coatings
  of `C_4`, Application 46): `χ* = (g−1)/(g−2)` exactly.
-/

namespace HsLean

open Finset

/-! ### Refutation, `g = 6` -/

/-- **Hochstättler–Steiner Conjecture 2 is false for `g = 6`.** -/
theorem hs_conjecture2_at6_false : ¬ HSConjecture2At 6 := by
  intro h
  have h1 := h (Fin 56) H1.D H1.planar H1.digirth
  have h2 := H1.starChromatic_ge
  norm_num at h1 h2
  linarith

/-- **Hochstättler–Steiner Conjecture 2 is false.** -/
theorem hs_conjecture2_false : ¬ HSConjecture2 :=
  fun h => hs_conjecture2_at6_false (h 6 (by norm_num))

/-- The explicit witness: `H_1` is planar, has digirth exactly 6, every acyclic set has at most
44 of its 56 vertices (and one has 44), and `χ*(H_1) ≥ χ_f(H_1) ≥ 14/11 > 5/4`. -/
theorem H1_witness :
    IsPlanarDigraph H1.D ∧ DigirthGE H1.D 6 ∧ (∃ w, IsDirCycle H1.D 6 w) ∧
    (∀ F : Finset (Fin 56), IsAcyclicSet H1.D (F : Set (Fin 56)) → F.card ≤ 44) ∧
    (∃ F : Finset (Fin 56), IsAcyclicSet H1.D (F : Set (Fin 56)) ∧ F.card = 44) ∧
    (14 / 11 : ℝ) ≤ fracDichromatic H1.D ∧ fracDichromatic H1.D ≤ starChromatic H1.D ∧
    (5 / 4 : ℝ) < 14 / 11 := by
  refine ⟨H1.planar, H1.digirth, H1.girth_cycle, H1.acyclic_card_le, H1.max_acyclic, ?_,
    fracDichromatic_le_starChromatic H1.loopless, by norm_num⟩
  have := H1.fracDichromatic_ge
  norm_num at this ⊢
  exact this

/-- The same with `χ*` as in HS Definition 6 (real colourings). -/
theorem hs_conjecture2_real_at6_false : ¬ HSConjecture2RealAt 6 := by
  intro h
  have h1 := h (Fin 56) H1.D H1.planar H1.digirth
  rw [starChromaticReal_eq H1.loopless] at h1
  have h2 := H1.starChromatic_ge
  norm_num at h1 h2
  linarith

theorem hs_conjecture2_real_false : ¬ HSConjecture2Real :=
  fun h => hs_conjecture2_real_at6_false (h 6 (by norm_num))

/-- HS's reformulation ("a colouring with g − 1 colours so that each directed cycle contains
each colour") is false for `g = 6`: five colour classes would each need 12 vertices. -/
theorem hs_conjecture2_colour_at6_false : ¬ HSConjecture2ColourAt 6 := by
  intro h
  exact not_colourForm (D := H1.D) (m := 5) (α := 44) H1.acyclic_card_le (by simp)
    (h (Fin 56) H1.D H1.planar H1.digirth)

/-! ### Refutation, `g = 7, 8` -/

theorem hs_conjecture2_at7_false : ¬ HSConjecture2At 7 := by
  intro h
  have h1 := h (Fin 68) H1g7.D H1g7.planar H1g7.digirth
  have h2 := H1g7.starChromatic_ge
  norm_num at h1 h2
  linarith

theorem hs_conjecture2_at8_false : ¬ HSConjecture2At 8 := by
  intro h
  have h1 := h (Fin 80) H1g8.D H1g8.planar H1g8.digirth
  have h2 := H1g8.starChromatic_ge
  norm_num at h1 h2
  linarith

/-! ### Equality for `g = 4, …, 10` -/

/-- **HS's open question has a positive answer for `g = 4, …, 10`.** -/
theorem hs_equality : ∀ g : ℕ, 4 ≤ g → g ≤ 10 → HSEqualityAt g := by
  intro g h1 h2
  interval_cases g
  · exact ⟨_, inferInstance, inferInstance, E4.D, E4.planar, E4.digirth, E4.girth_cycle,
      by rw [E4.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E5.D, E5.planar, E5.digirth, E5.girth_cycle,
      by rw [E5.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E6.D, E6.planar, E6.digirth, E6.girth_cycle,
      by rw [E6.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E7.D, E7.planar, E7.digirth, E7.girth_cycle,
      by rw [E7.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E8.D, E8.planar, E8.digirth, E8.girth_cycle,
      by rw [E8.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E9.D, E9.planar, E9.digirth, E9.girth_cycle,
      by rw [E9.starChromatic_eq]; norm_num⟩
  · exact ⟨_, inferInstance, inferInstance, E10.D, E10.planar, E10.digirth, E10.girth_cycle,
      by rw [E10.starChromatic_eq]; norm_num⟩

/-- The same with `χ*` as in HS Definition 6. -/
theorem hs_equality_real : ∀ g : ℕ, 4 ≤ g → g ≤ 10 →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Digraph V), IsPlanarDigraph D ∧
      DigirthGE D g ∧ (∃ w, IsDirCycle D g w) ∧
      starChromaticReal D = ((g : ℝ) - 1) / ((g : ℝ) - 2) := by
  intro g h1 h2
  obtain ⟨V, _, _, D, hp, hd, hc, hs⟩ := hs_equality g h1 h2
  refine ⟨V, inferInstance, inferInstance, D, hp, hd, hc, ?_⟩
  rw [starChromaticReal_eq (loopless_of_digirthGE hd (by omega)), hs]

end HsLean
