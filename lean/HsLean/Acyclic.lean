import HsLean.CheckSound
import HsLean.Statement

/-!
# Acyclic sets of digraphs: general facts and certificates

* `not_acyclic_of_closedWalk`, `not_acyclic_of_transGen`: a closed directed walk of positive
  length inside `S` yields a directed cycle inside `S` (a shortest closed walk has no repeated
  vertex).
* `exchange`: **Dreyer–Pinlou–Valicov, Lemma 35, the exchange step** (arXiv:2605.12279): let
  `s` have in-neighbours only `a1, a2` and out-neighbours only `b1, b2`, with arcs `a1 → b1`
  and `a2 → b2` ("link vertex"). If `F` is acyclic and `s ∉ F`, then `F − a1 + s` or
  `F − a2 + s` is acyclic. (DPV state it for feedback vertex sets, the complements.)
* `exists_acyclic_superset`: iterating it, every acyclic set is dominated in size by an acyclic
  set containing all link vertices of a given list (as long as no `a_i` is itself listed).
* `acyclic_of_rank`: a rank function increasing along arcs inside `S` certifies `S` acyclic.
* `isDirCycle_of_cycOk`, `isCycleMask_of_cycOk`: a vertex list checked by `cycOk` is a
  directed cycle, so every acyclic set misses one of its vertices.
* `digirthGE_of_girthOk`: soundness of the kernel digirth check `girthOk` (`HsLean/Defs.lean`).
-/

namespace HsLean

open Finset

variable {V : Type*} (D : Digraph V)

/-- An arc of `D` with both ends in `S`. -/
def ArcIn (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ D.Adj a b

variable {D}

theorem IsAcyclicSet.mono {S T : Set V} (hT : IsAcyclicSet D T) (h : S ⊆ T) :
    IsAcyclicSet D S := by
  intro k w hw
  obtain ⟨i, hi, h'⟩ := hT k w hw
  exact ⟨i, hi, fun hs => h' (h hs)⟩

variable (D)

/-- A closed walk of positive length inside `S` gives a directed cycle inside `S`. -/
theorem not_acyclic_of_closedWalk {S : Set V} :
    ∀ (m : ℕ) (w : ℕ → V), 0 < m → w m = w 0 → (∀ i < m, ArcIn D S (w i) (w (i + 1))) →
      ¬ IsAcyclicSet D S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm hc hw hS
    by_cases hinj : Set.InjOn w (Set.Iio m)
    · obtain ⟨i, hi, hni⟩ := hS m w ⟨hm, fun i hi => (hw i hi).2.2, hc, hinj⟩
      exact hni (hw i hi).1
    · have key : ∀ i j, i < j → j < m → w i = w j → False := by
        intro i j hij hj he
        refine ih (j - i) (by omega) (fun t => w (i + t)) (by omega) ?_ ?_ hS
        · show w (i + (j - i)) = w (i + 0)
          rw [show i + (j - i) = j by omega, Nat.add_zero]
          exact he.symm
        · intro t ht
          have := hw (i + t) (by omega)
          simpa only [Nat.add_assoc] using this
      apply hinj
      intro i hi j hj he
      have hi' : i < m := hi
      have hj' : j < m := hj
      rcases lt_trichotomy i j with h | h | h
      · exact (key i j h hj' he).elim
      · exact h
      · exact (key j i h hi' he.symm).elim

/-- A `ReflTransGen` chain as a sequence. -/
theorem exists_seq_of_rtg {R : V → V → Prop} {x y : V} (h : Relation.ReflTransGen R x y) :
    ∃ (m : ℕ) (w : ℕ → V), w 0 = x ∧ w m = y ∧ ∀ i < m, R (w i) (w (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, w, h0, hm, hw⟩ := ih
    refine ⟨m + 1, fun i => if i ≤ m then w i else c, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases him : i + 1 ≤ m
    · simp only [show i ≤ m by omega, him, if_true]
      exact hw i (by omega)
    · obtain rfl : i = m := by omega
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
      rw [hm]
      exact hbc

/-- A closed `ArcIn S`-walk of positive length: `S` is not acyclic. -/
theorem not_acyclic_of_transGen {S : Set V} {x : V} (h : Relation.TransGen (ArcIn D S) x x) :
    ¬ IsAcyclicSet D S := by
  obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨m, w, h0, hm, hw⟩ := exists_seq_of_rtg hyx
  refine not_acyclic_of_closedWalk D (m + 1) (fun i => if i = 0 then x else w (i - 1))
    (by omega) (by simp [hm]) ?_
  intro i hi
  rcases i with _ | i
  · simp only [if_true, Nat.zero_add, one_ne_zero, if_false, Nat.sub_self, h0]
    exact hxy
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact hw i (by omega)

/-- The arcs of a sequence give a chain inside `S` between any two indices. -/
theorem rtg_of_seq {S : Set V} (w : ℕ → V) (k : ℕ) (hadj : ∀ i < k, D.Adj (w i) (w (i + 1)))
    (a b : ℕ) (hab : a ≤ b) (hbk : b ≤ k) (hS : ∀ t, a ≤ t → t ≤ b → w t ∈ S) :
    Relation.ReflTransGen (ArcIn D S) (w a) (w b) := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b hab ih =>
    exact (ih (by omega) (fun t h1 h2 => hS t h1 (by omega))).tail
      ⟨hS b hab (by omega), hS (b + 1) (by omega) le_rfl, hadj b (by omega)⟩

/-- A directed cycle through `w i` of length `≥ 2` whose other vertices lie in `S` gives an
in-neighbour `x` and an out-neighbour `y` of `w i` in `S` and a chain from `y` to `x` in `S`. -/
theorem cycle_through {S : Set V} {k : ℕ} {w : ℕ → V} (hc : IsDirCycle D k w) (hk2 : 2 ≤ k)
    {i : ℕ} (hi : i < k) (hS : ∀ t < k, t ≠ i → w t ∈ S) :
    ∃ x y, D.Adj x (w i) ∧ D.Adj (w i) y ∧ x ∈ S ∧ y ∈ S ∧
      Relation.ReflTransGen (ArcIn D S) y x := by
  obtain ⟨hk, hadj, hcl, -⟩ := hc
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    refine ⟨w (k - 1), w 1, ?_, ?_, hS _ (by omega) (by omega), hS 1 (by omega) (by omega), ?_⟩
    · have := hadj (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega, hcl] at this
    · simpa using hadj 0 hk
    · exact rtg_of_seq D w k hadj 1 (k - 1) (by omega) (by omega)
        (fun t h1 h2 => hS t (by omega) (by omega))
  · rcases Nat.lt_or_ge (i + 1) k with hik | hik
    · refine ⟨w (i - 1), w (i + 1), ?_, hadj i hi, hS _ (by omega) (by omega),
        hS _ hik (by omega), ?_⟩
      · have := hadj (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      · have p1 := rtg_of_seq D w k hadj (i + 1) k (by omega) le_rfl (S := S)
          (fun t h1 h2 => by
            rcases Nat.lt_or_ge t k with h | h
            · exact hS t h (by omega)
            · rw [show t = k by omega, hcl]; exact hS 0 hk (by omega))
        have p2 := rtg_of_seq D w k hadj 0 (i - 1) (by omega) (by omega) (S := S)
          (fun t h1 h2 => hS t (by omega) (by omega))
        rw [hcl] at p1
        exact p1.trans p2
    · have hik' : i + 1 = k := by omega
      refine ⟨w (i - 1), w 0, ?_, ?_, hS _ (by omega) (by omega), hS 0 hk (by omega), ?_⟩
      · have := hadj (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      · have := hadj i hi
        rwa [hik', hcl] at this
      · exact rtg_of_seq D w k hadj 0 (i - 1) (by omega) (by omega)
          (fun t h1 h2 => hS t (by omega) (by omega))

/-- Half of the exchange step. -/
theorem exchange_half {F : Set V} (hF : IsAcyclicSet D F) {s a1 a2 b1 b2 : V}
    (hin : ∀ x, D.Adj x s → x = a1 ∨ x = a2) (hout : ∀ y, D.Adj s y → y = b1 ∨ y = b2)
    (h2 : D.Adj a2 b2) (hs1 : a1 ≠ s) (hs2 : a2 ≠ s)
    (hn : ¬ IsAcyclicSet D (insert s (F \ {a1}))) :
    Relation.ReflTransGen (ArcIn D F) b1 a2 ∧ a2 ∈ F ∧ b1 ∈ F := by
  unfold IsAcyclicSet at hn
  push Not at hn
  obtain ⟨k, w, hc, hmem⟩ := hn
  have hmem' : ∀ i < k, w i = s ∨ w i ∈ F \ {a1} := fun i hi => hmem i hi
  have hex : ∃ i < k, w i = s := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi, hni⟩ := hF k w hc
    rcases hmem' i hi with h | h
    · exact hno i hi h
    · exact hni h.1
  obtain ⟨i, hi, hwi⟩ := hex
  have hne : ∀ t < k, t ≠ i → w t ≠ s := fun t ht hti he =>
    hti (hc.2.2.2 ht hi (he.trans hwi.symm))
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by have := hc.1; omega
    have hi0 : i = 0 := by omega
    subst hk1 hi0
    have := hc.2.1 0 (by omega)
    simp only [Nat.zero_add] at this
    rw [hc.2.2.1, hwi] at this
    rcases hin s this with h | h
    · exact hs1 h.symm
    · exact hs2 h.symm
  obtain ⟨x, y, hxs, hsy, hx, hy, hp⟩ := cycle_through D hc hk2 hi (S := F \ {a1})
    (fun t ht hti => (hmem' t ht).resolve_left (hne t ht hti))
  rw [hwi] at hxs hsy
  have hxF : x ∈ F := hx.1
  have hxa : x = a2 := (hin x hxs).resolve_left hx.2
  have hp' : Relation.ReflTransGen (ArcIn D F) y x :=
    hp.mono (fun a b h => ⟨h.1.1, h.2.1.1, h.2.2⟩)
  rw [hxa] at hp' hxF
  rcases hout y hsy with hy1 | hy2
  · rw [hy1] at hp' hy
    exact ⟨hp', hxF, hy.1⟩
  · exfalso
    rw [hy2] at hp' hy
    exact not_acyclic_of_transGen D (Relation.TransGen.head' ⟨hxF, hy.1, h2⟩ hp') hF

/-- **The exchange step of Dreyer–Pinlou–Valicov, Lemma 35.** -/
theorem exchange {F : Set V} (hF : IsAcyclicSet D F) {s a1 a2 b1 b2 : V}
    (hin : ∀ x, D.Adj x s → x = a1 ∨ x = a2) (hout : ∀ y, D.Adj s y → y = b1 ∨ y = b2)
    (h1 : D.Adj a1 b1) (h2 : D.Adj a2 b2) (hs1 : a1 ≠ s) (hs2 : a2 ≠ s) :
    IsAcyclicSet D (insert s (F \ {a1})) ∨ IsAcyclicSet D (insert s (F \ {a2})) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  obtain ⟨p1, ha2, hb1⟩ := exchange_half D hF hin hout h2 hs1 hs2 n1
  obtain ⟨p2, ha1, hb2⟩ := exchange_half D hF (fun x hx => (hin x hx).symm)
    (fun y hy => (hout y hy).symm) h1 hs2 hs1 n2
  exact not_acyclic_of_transGen D (Relation.TransGen.head' ⟨ha1, hb1, h1⟩
    (p1.trans (Relation.ReflTransGen.head ⟨ha2, hb2, h2⟩ p2))) hF

/-- The hypotheses of the exchange step for a link vertex `e = (s, a1, a2, b1, b2)`. -/
def LinkOk (e : V × V × V × V × V) : Prop :=
  (∀ x, D.Adj x e.1 → x = e.2.1 ∨ x = e.2.2.1) ∧
  (∀ y, D.Adj e.1 y → y = e.2.2.2.1 ∨ y = e.2.2.2.2) ∧
  D.Adj e.2.1 e.2.2.2.1 ∧ D.Adj e.2.2.1 e.2.2.2.2 ∧ e.2.1 ≠ e.1 ∧ e.2.2.1 ≠ e.1

/-- **Iterated exchange** (DPV Lemma 35): if every listed link vertex satisfies `LinkOk` and its
in-neighbours `a1, a2` are not listed, every acyclic set `F` is dominated in size by an acyclic
set containing all listed link vertices. -/
theorem exists_acyclic_superset [DecidableEq V] (L : List (V × V × V × V × V))
    (hL : ∀ e ∈ L, LinkOk D e ∧ e.2.1 ∉ L.map Prod.fst ∧ e.2.2.1 ∉ L.map Prod.fst)
    (F : Finset V) (hF : IsAcyclicSet D (F : Set V)) :
    ∃ F' : Finset V, IsAcyclicSet D (F' : Set V) ∧ F.card ≤ F'.card ∧ ∀ e ∈ L, e.1 ∈ F' := by
  set Ls := (L.map Prod.fst).toFinset with hLs
  suffices H : ∀ m, ∀ F : Finset V, (Ls \ F).card = m → IsAcyclicSet D (F : Set V) →
      ∃ F' : Finset V, IsAcyclicSet D (F' : Set V) ∧ F.card ≤ F'.card ∧ ∀ e ∈ L, e.1 ∈ F' from
    H _ F rfl hF
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hm hF
    by_cases hall : ∀ e ∈ L, e.1 ∈ F
    · exact ⟨F, hF, le_rfl, hall⟩
    push Not at hall
    obtain ⟨e, he, hs⟩ := hall
    obtain ⟨⟨hin, hout, h1, h2, hs1, hs2⟩, ha1, ha2⟩ := hL e he
    have heL : e.1 ∈ Ls := by
      rw [hLs, List.mem_toFinset, List.mem_map]; exact ⟨e, he, rfl⟩
    have key : ∀ a, a ∉ Ls → IsAcyclicSet D (insert e.1 ((F : Set V) \ {a})) →
        ∃ F' : Finset V, IsAcyclicSet D (F' : Set V) ∧ F.card ≤ F'.card ∧
          ∀ e ∈ L, e.1 ∈ F' := by
      intro a ha hacyc
      have hcoe : ((insert e.1 (F.erase a) : Finset V) : Set V) =
          insert e.1 ((F : Set V) \ {a}) := by
        rw [Finset.coe_insert, Finset.coe_erase]
      have hlt : (Ls \ insert e.1 (F.erase a)).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e.1, Finset.mem_sdiff.2 ⟨heL, hs⟩, ?_⟩
          simp
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hx.1, fun hxF => hx.2 ?_⟩
          have hxa : x ≠ a := fun h => ha (h ▸ hx.1)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxa, hxF⟩)
      obtain ⟨F', h1', h2', h3'⟩ := ih _ hlt (insert e.1 (F.erase a)) rfl (hcoe ▸ hacyc)
      refine ⟨F', h1', le_trans ?_ h2', h3'⟩
      have hnm : e.1 ∉ F.erase a := fun h => hs (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnm]
      have := Finset.pred_card_le_card_erase (s := F) (a := a)
      omega
    have hnot : ∀ a, a ∉ L.map Prod.fst → a ∉ Ls := fun a h h' => h (by
      rw [hLs, List.mem_toFinset] at h'; exact h')
    rcases exchange D hF hin hout h1 h2 hs1 hs2 with h | h
    · exact key _ (hnot _ ha1) h
    · exact key _ (hnot _ ha2) h

/-- A rank function increasing along every arc inside `S` certifies that `S` is acyclic. -/
theorem acyclic_of_rank {S : Set V} (r : V → ℕ)
    (h : ∀ u v, u ∈ S → v ∈ S → D.Adj u v → r u < r v) : IsAcyclicSet D S := by
  intro k w ⟨hk, hadj, hcl, _⟩
  by_contra hno
  push Not at hno
  have hmem : ∀ t ≤ k, w t ∈ S := fun t ht => by
    rcases Nat.lt_or_ge t k with h' | h'
    · exact hno t h'
    · rw [show t = k by omega, hcl]; exact hno 0 hk
  have key : ∀ t, t ≤ k → 0 < t → r (w 0) < r (w t) := by
    intro t
    induction t with
    | zero => intro _ h0; omega
    | succ t ih =>
      intro ht _
      have hst := h (w t) (w (t + 1)) (hmem t (by omega)) (hmem (t + 1) ht) (hadj t (by omega))
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; exact hst
      · exact lt_trans (ih (by omega) h0) hst
  have := key k le_rfl hk
  rw [hcl] at this
  exact lt_irrefl _ this

/-! ### Cycles given as vertex lists -/

/-- `l` is the vertex sequence of a directed cycle: nonempty, no repeated vertex, and each vertex
has an arc to the next one (cyclically). -/
def cycOk [DecidableEq V] [DecidableRel D.Adj] [Inhabited V] (l : List V) : Bool :=
  decide (l ≠ []) && decide l.Nodup &&
    (List.range l.length).all fun i =>
      decide (D.Adj (l.getD i default) (l.getD ((i + 1) % l.length) default))

theorem isDirCycle_of_cycOk [DecidableEq V] [DecidableRel D.Adj] [Inhabited V] {l : List V}
    (h : cycOk D l = true) :
    IsDirCycle D l.length (fun t => l.getD (t % l.length) default) := by
  simp only [cycOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  obtain ⟨⟨hne, hnd⟩, hadj⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  refine ⟨hpos, fun i hi => ?_, by simp, fun i hi j hj he => ?_⟩
  · beta_reduce
    rw [Nat.mod_eq_of_lt hi]; exact hadj i hi
  · have hi' : i < l.length := hi
    have hj' : j < l.length := hj
    simp only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj', List.getD_eq_getElem _ _ hi',
      List.getD_eq_getElem _ _ hj'] at he
    exact (hnd.getElem_inj_iff).1 he

/-- The vertices of a listed cycle cannot all lie in an acyclic set. -/
theorem exists_not_mem_of_cycOk [DecidableEq V] [DecidableRel D.Adj] [Inhabited V]
    {l : List V} (h : cycOk D l = true) {S : Set V} (hS : IsAcyclicSet D S) :
    ∃ v ∈ l, v ∉ S := by
  obtain ⟨i, hi, hni⟩ := hS _ _ (isDirCycle_of_cycOk D h)
  refine ⟨_, ?_, hni⟩
  rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem isCycleMask_of_cycOk {n : ℕ} [NeZero n] (D : Digraph (Fin n)) [DecidableRel D.Adj]
    {l : List (Fin n)} (h : cycOk D l = true) :
    IsCycleMask (fun F : Finset (Fin n) => IsAcyclicSet D (F : Set (Fin n))) (maskOf l) := by
  intro F hF
  obtain ⟨v, hv, hvF⟩ := exists_not_mem_of_cycOk D h hF
  exact ⟨v, by rw [testBit_maskOf]; simpa using hv, hvF⟩

/-! ### The digirth check -/

lemma stepAux_spec (M : ℕ) : ∀ (as : List ℕ) (i u : ℕ), i ≤ u → u < i + as.length →
    M.testBit u = true → ∀ b, (as.getD (u - i) 0).testBit b = true →
      (stepAux M i as).testBit b = true
  | [], i, u, h1, h2, _, _, _ => by simp at h2; omega
  | a :: as, i, u, h1, h2, hM, b, hb => by
    simp only [stepAux, tb_lor, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · left
      simp only [Nat.sub_self, List.getD_cons_zero] at hb
      simp [hM, hb]
    · right
      refine stepAux_spec M as (i + 1) u hlt (by simp at h2; omega) hM b ?_
      have : u - i = (u - (i + 1)) + 1 := by omega
      rw [this, List.getD_cons_succ] at hb
      exact hb

theorem digirthGE_of_girthOk {n : ℕ} (D : Digraph (Fin n)) (g : ℕ) (outM : List ℕ)
    (hlen : outM.length = n) (hout : ∀ u v : Fin n, D.Adj u v → (outM.getD u 0).testBit v = true)
    (h : girthOk n g outM = true) : DigirthGE D g := by
  intro k w ⟨hk, hadj, hcl, _⟩
  by_contra hlt
  push Not at hlt
  -- the bit of `w t` is set after `t` steps from `w 0`
  have key : ∀ t, ∀ (u : ℕ → Fin n) (M : ℕ), (∀ j < t, D.Adj (u j) (u (j + 1))) →
      M.testBit (u 0) = true → (iterStep outM t M).testBit (u t) = true := by
    intro t
    induction t with
    | zero => intro u M _ hM; simpa [iterStep] using hM
    | succ t ih =>
      intro u M hu hM
      simp only [iterStep]
      refine ih (fun j => u (j + 1)) _ (fun j hj => hu (j + 1) (by omega)) ?_
      refine stepAux_spec M outM 0 (u 0) (Nat.zero_le _) (by simp [hlen]) hM _ ?_
      simpa using hout _ _ (hu 0 (by omega))
  have h1 := key k w (1 <<< (w 0 : ℕ)) hadj (by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self])
  rw [hcl] at h1
  simp only [girthOk, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have := h (w 0) (w 0).isLt (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at this
  change (iterStep outM k (Nat.shiftLeft 1 (w 0 : ℕ))).testBit (w 0) = false at this
  rw [show Nat.shiftLeft 1 (w 0 : ℕ) = 1 <<< (w 0 : ℕ) from rfl, h1] at this
  exact Bool.noConfusion this

end HsLean
