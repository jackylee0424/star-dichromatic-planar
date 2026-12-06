import HsLean.Colouring

/-!
# The real form of the star dichromatic number (HS Definition 6) equals the discrete form

Hochstättler–Steiner define `χ*(D)` as the infimum of the `p ≥ 1` for which an acyclic
`p`-colouring `c : V → [0, p)` exists (Definition 6), and prove (Proposition 4) that it equals
`inf {k/d : acyclic (k, d)-colouring}`. Both directions are proved here, following their proof:

* `colouring_of_pColouring`: from an acyclic `p`-colouring and `p < k/d`, the colouring
  `v ↦ ⌊k c(v)/p⌋ ∈ ℤ_k` is an acyclic `(k, d)`-colouring. (HS take `k/d ≥ p`; the strict
  inequality leaves room to shift the interval so that it is open at both ends.)
* `pColouring_of_colouring`: from an acyclic `(k, d)`-colouring, `v ↦ c(v)/d` is an acyclic
  `k/d`-colouring.
* `starChromaticReal_eq`: `starChromaticReal D = starChromatic D` for every finite loopless
  digraph.
-/

namespace HsLean

open Finset

variable {V : Type*} {D : Digraph V}

/-! ### `rmod` -/

lemma rmod_nonneg {p : ℝ} (hp : 0 < p) (y : ℝ) : 0 ≤ rmod y p := by
  have h := Int.floor_le (y / p)
  have : (⌊y / p⌋ : ℝ) * p ≤ y := by rwa [le_div_iff₀ hp] at h
  simp only [rmod]; linarith

lemma rmod_lt {p : ℝ} (hp : 0 < p) (y : ℝ) : rmod y p < p := by
  have h := Int.lt_floor_add_one (y / p)
  have : y < ((⌊y / p⌋ : ℝ) + 1) * p := by rwa [div_lt_iff₀ hp] at h
  simp only [rmod]; linarith

lemma rmod_add_int_mul {p : ℝ} (hp : 0 < p) (y : ℝ) (t : ℤ) :
    rmod (y + t * p) p = rmod y p := by
  simp only [rmod]
  have : (y + t * p) / p = y / p + t := by field_simp
  rw [this, Int.floor_add_intCast]
  push_cast; ring

lemma rmod_eq_self {p y : ℝ} (hp : 0 < p) (h0 : 0 ≤ y) (h1 : y < p) : rmod y p = y := by
  simp only [rmod]
  have : ⌊y / p⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg h0 hp.le, (div_lt_one hp).2 h1⟩
  simp [this]

lemma rmod_sub_rmod {p : ℝ} (hp : 0 < p) (y a : ℝ) : rmod (y - rmod a p) p = rmod (y - a) p := by
  have : y - rmod a p = (y - a) + (⌊a / p⌋ : ℤ) * p := by simp only [rmod]; ring
  rw [this, rmod_add_int_mul hp]

/-! ### From real colourings to `(k, d)`-colourings (HS Proposition 4, first part) -/

theorem colouring_of_pColouring {p : ℝ} (hp1 : 1 ≤ p) {c : V → ℝ}
    (hc : IsAcyclicPColouring D p c) {k d : ℕ} (hd : 0 < d) (hlt : p * d < k) :
    IsAcyclicColouring D k d (fun v => ((⌊(k : ℝ) * c v / p⌋.toNat : ℕ) : ZMod k)) := by
  have hp : 0 < p := by linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by nlinarith
  have hdk : d < k := by
    have : (d : ℝ) < k := by nlinarith
    exact_mod_cast this
  haveI : NeZero k := ⟨by omega⟩
  intro i
  have hpdk : p * d / k < 1 := by rw [div_lt_one hkR]; exact hlt
  set ε : ℝ := (1 - p * d / k) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : p * d / k + ε ≤ 1 := by rw [hε]; linarith
  set a0 : ℝ := (i.val : ℝ) * p / k - ε with ha0
  refine (hc.2 (rmod a0 p) (rmod_nonneg hp _) (rmod_lt hp _)).mono ?_
  rintro v ⟨j, hj, hv⟩
  obtain ⟨hc0, hcp⟩ := hc.1 v
  set x : ℝ := (k : ℝ) * c v / p with hx
  have hx0 : 0 ≤ x := by positivity
  have hxk : x < k := by
    rw [hx, div_lt_iff₀ hp]
    nlinarith
  set m : ℕ := ⌊x⌋.toNat with hmdef
  have hm : (m : ℝ) = ⌊x⌋ := by
    have h := Int.toNat_of_nonneg (Int.floor_nonneg.2 hx0)
    rw [hmdef, ← h]
    push_cast
    rfl
  have hfl := Int.floor_le x
  have hfl1 := Int.lt_floor_add_one x
  have hmk : m < k := by
    have : (m : ℝ) < k := by rw [hm]; linarith
    exact_mod_cast this
  have hval := congrArg ZMod.val hv
  simp only at hval
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmk, ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show j < k by omega)] at hval
  have hq := Nat.mod_add_div (i.val + j) k
  rw [← hval] at hq
  set q := (i.val + j) / k
  have hqR : (m : ℝ) + k * q = i.val + j := by exact_mod_cast hq
  set r : ℝ := (j + (x - m)) * p / k + ε with hr
  have hj' : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj
  have hr0 : 0 < r := by
    have : 0 ≤ (j + (x - m)) * p / k := by
      apply div_nonneg _ hkR.le
      apply mul_nonneg _ hp.le
      have : (0 : ℝ) ≤ j := by positivity
      linarith
    linarith
  have hr1 : r < 1 := by
    have : (j + (x - m)) * p / k < p * d / k := by
      rw [div_lt_div_iff_of_pos_right hkR]
      nlinarith
    linarith
  have key : rmod (c v - rmod a0 p) p = r := by
    rw [rmod_sub_rmod hp]
    have e : c v - a0 = r + (-(q : ℤ) : ℤ) * p := by
      rw [hr, ha0, show (m : ℝ) = i.val + j - k * q by linarith, hx]
      push_cast
      field_simp
      ring
    rw [e, rmod_add_int_mul hp, rmod_eq_self hp hr0.le (by linarith)]
  show 0 < rmod (c v - rmod a0 p) p ∧ rmod (c v - rmod a0 p) p < 1
  rw [key]
  exact ⟨hr0, hr1⟩

/-! ### From `(k, d)`-colourings to real colourings (HS Proposition 4, second part) -/

theorem pColouring_of_colouring {k d : ℕ} (hd : 0 < d) (hdk : d ≤ k) {c : V → ZMod k}
    (hc : IsAcyclicColouring D k d c) :
    IsAcyclicPColouring D ((k : ℝ) / d) (fun v => ((c v).val : ℝ) / d) := by
  haveI : NeZero k := ⟨by omega⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by
    have : (0 : ℕ) < k := by omega
    exact_mod_cast this
  have hp : (0 : ℝ) < k / d := by positivity
  refine ⟨fun v => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_div_iff_of_pos_right hdR]
    exact_mod_cast ZMod.val_lt (c v)
  intro a _ _
  set b : ℝ := d * a with hb
  set i : ZMod k := ((⌊b⌋ + 1 : ℤ) : ZMod k) with hi
  refine (hc i).mono ?_
  rintro v ⟨h0, h1⟩
  simp only [rmod] at h0 h1
  set val : ℕ := (c v).val with hval
  set t : ℤ := ⌊((val : ℝ) / d - a) / (k / d)⌋ with ht
  have e1 : ((val : ℝ) / d - a - t * (k / d)) * d = val - b - t * k := by
    rw [hb]; field_simp
  have hlo : 0 < (val : ℝ) - b - t * k := by
    rw [← e1]; exact mul_pos h0 hdR
  have hhi : (val : ℝ) - b - t * k < d := by
    rw [← e1]; nlinarith
  set J : ℤ := val - ⌊b⌋ - 1 - t * k with hJ
  have hJR : (J : ℝ) = (val - b - t * k) + (b - ⌊b⌋) - 1 := by rw [hJ]; push_cast; ring
  have hf0 := Int.floor_le b
  have hf1 := Int.lt_floor_add_one b
  have hJ0 : 0 ≤ J := by
    have : (-1 : ℝ) < J := by rw [hJR]; linarith
    have : (-1 : ℤ) < J := by exact_mod_cast this
    omega
  have hJd : J < d := by
    have : (J : ℝ) < d := by rw [hJR]; linarith
    exact_mod_cast this
  refine ⟨J.toNat, by omega, ?_⟩
  have hcv : c v = ((val : ℤ) : ZMod k) := by
    rw [hval, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hvalJ : (val : ℤ) = (⌊b⌋ + 1) + J + t * k := by rw [hJ]; ring
  rw [hcv, hvalJ, hi]
  have hJn : ((J.toNat : ℕ) : ZMod k) = ((J : ℤ) : ZMod k) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hJ0]
  rw [hJn]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-! ### The two forms agree -/

/-- Every finite loopless digraph has an acyclic `p`-colouring for some `p ≥ 1`. -/
theorem exists_pColouring_of_loopless [Fintype V] (hloop : ∀ v, ¬ D.Adj v v) :
    ∃ p : ℝ, 1 ≤ p ∧ ∃ c : V → ℝ, IsAcyclicPColouring D p c := by
  obtain ⟨k, d, hd, hdk, c, hc⟩ := exists_colouring_of_loopless hloop
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(k : ℝ) / d, ?_, _, pColouring_of_colouring hd hdk hc⟩
  rw [le_div_iff₀ hdR, one_mul]
  exact_mod_cast hdk

/-- An acyclic `p`-colouring with `p ≥ 1` gives `χ*(D) ≤ p` (discrete form). -/
theorem starChromatic_le_of_pColouring {p : ℝ} (hp1 : 1 ≤ p) {c : V → ℝ}
    (hc : IsAcyclicPColouring D p c) : starChromatic D ≤ p := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn hy
  have hq0 : (0 : ℝ) < q := by linarith
  have hnum : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqk : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    have := Int.toNat_of_nonneg hnum.le
    exact_mod_cast this.symm
  have hlt : p * q.den < q.num.toNat := by
    rw [hqk, lt_div_iff₀ hden] at hpq
    exact hpq
  have hdk : q.den ≤ q.num.toNat := by
    have : (q.den : ℝ) ≤ q.num.toNat := by nlinarith
    exact_mod_cast this
  have := starChromatic_le_of_colouring q.den_pos hdk (colouring_of_pColouring hp1 hc q.den_pos hlt)
  rw [← hqk] at this
  linarith

/-- **HS Proposition 4**: for every finite loopless digraph, the real form of `χ*` (HS
Definition 6) equals the discrete form `inf k/d`. -/
theorem starChromaticReal_eq [Fintype V] (hloop : ∀ v, ¬ D.Adj v v) :
    starChromaticReal D = starChromatic D := by
  apply le_antisymm
  · -- every `k/d` is admissible in the real form
    obtain ⟨k, d, hd, hdk, c, hc⟩ := exists_colouring_of_loopless hloop
    unfold starChromatic
    refine le_csInf ⟨(k : ℝ) / d, k, d, hd, hdk, ⟨c, hc⟩, rfl⟩ ?_
    rintro r ⟨k, d, hd, hdk, ⟨c, hc⟩, rfl⟩
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    unfold starChromaticReal
    refine csInf_le ⟨1, fun p hp => hp.1⟩ ⟨?_, _, pColouring_of_colouring hd hdk hc⟩
    rw [le_div_iff₀ hdR, one_mul]
    exact_mod_cast hdk
  · obtain ⟨p, hp1, c, hc⟩ := exists_pColouring_of_loopless hloop
    unfold starChromaticReal
    refine le_csInf ⟨p, hp1, c, hc⟩ ?_
    rintro p ⟨hp1, c, hc⟩
    exact starChromatic_le_of_pColouring hp1 hc

end HsLean
