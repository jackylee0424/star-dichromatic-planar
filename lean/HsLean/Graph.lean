import HsLean.Colouring
import HsLean.Planar

/-!
# Digraphs on `Fin n` given by an arc list, and the certificate lemmas used for them

* `digraphOf n arcs`: the digraph whose arcs are the listed pairs.
* `planar_of_drawing`: an integer straight-line drawing checked edge by edge.
* `digirthGE_of_check`: the kernel digirth check `girthOk`.
* `acyclic_card_le_of_links`: **every acyclic set has at most `α` vertices**, from
  (1) the link vertices (Dreyer–Pinlou–Valicov, Lemma 35: `exists_acyclic_superset`), and
  (2) the branch and bound `chkG` started at "all link vertices kept", which here closes at once
  because the listed cycles have pairwise disjoint parts outside the link vertices.
* `acyclic_of_order`: a topological order certifies an acyclic set.
* `loopless_of_digirthGE`: digirth `≥ 2` excludes loops.
-/

namespace HsLean

open Finset

/-- The digraph on `Fin n` whose arcs are the listed pairs `(tail, head)` of natural numbers
(pairs with an entry `≥ n` are ignored; the data files have none). -/
def digraphOf (n : ℕ) (arcs : List (ℕ × ℕ)) : Digraph (Fin n) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ arcs

instance {n : ℕ} (arcs : List (ℕ × ℕ)) : DecidableRel (digraphOf n arcs).Adj :=
  fun u v => inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ arcs))

instance {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (e : V × V × V × V × V) : Decidable (LinkOk D e) := by
  unfold LinkOk; infer_instance

theorem planar_of_drawing {n : ℕ} (arcs : List (ℕ × ℕ)) (P : ℕ → ℤ × ℤ)
    (hinj : ∀ a b : Fin n, P a = P b → a = b)
    (hgen : ∀ e ∈ arcs, ∀ w : Fin n, (w : ℕ) ≠ e.1 → (w : ℕ) ≠ e.2 →
      orientZ (P e.1) (P e.2) (P w) ≠ 0)
    (hsep : ∀ e ∈ arcs, ∀ f ∈ arcs, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      SepZ (P e.1) (P e.2) (P f.1) (P f.2)) :
    IsPlanarDigraph (digraphOf n arcs) := by
  have hv : ∀ a b : Fin n, a ≠ b → (a : ℕ) ≠ b := fun a b h e => h (Fin.ext e)
  refine ⟨_, isPlaneDrawing_of_cert _ (fun v : Fin n => P v) (fun a b h => hinj a b h) ?_ ?_⟩
  · intro u v w huv hwu hwv
    rcases huv.2 with h | h
    · exact hgen _ h w (hv _ _ hwu) (hv _ _ hwv)
    · have := hgen _ h w (hv _ _ hwv) (hv _ _ hwu)
      rw [orientZ_swap]; simpa using this
  · intro u v x y huv hxy hux huy hvx hvy
    have a1 := hv _ _ hux; have a2 := hv _ _ huy; have a3 := hv _ _ hvx; have a4 := hv _ _ hvy
    rcases huv.2 with h1 | h1 <;> rcases hxy.2 with h2 | h2
    · exact hsep _ h1 _ h2 a1 a2 a3 a4
    · exact (hsep _ h1 _ h2 a2 a1 a4 a3).swap2
    · exact (hsep _ h1 _ h2 a3 a4 a1 a2).swap1
    · exact (hsep _ h1 _ h2 a4 a3 a2 a1).swap1.swap2

theorem digirthGE_of_check {n : ℕ} (arcs : List (ℕ × ℕ)) (g : ℕ) (outM : List ℕ)
    (hlen : outM.length = n) (hout : ∀ e ∈ arcs, (outM.getD e.1 0).testBit e.2 = true)
    (h : girthOk n g outM = true) : DigirthGE (digraphOf n arcs) g :=
  digirthGE_of_girthOk _ g outM hlen (fun u v huv => hout (u, v) huv) h

theorem loopless_of_digirthGE {V : Type*} {D : Digraph V} {g : ℕ} (h : DigirthGE D g)
    (hg : 2 ≤ g) : ∀ v, ¬ D.Adj v v := by
  intro v hv
  have := h 1 (fun _ => v) ⟨one_pos, fun i hi => by simpa using hv, rfl,
    fun i hi j hj _ => by
      have hi' : i < 1 := hi
      have hj' : j < 1 := hj
      omega⟩
  omega

theorem links_ok_of_linksOkB {n : ℕ} (arcs : List (ℕ × ℕ))
    (L : List (Fin n × Fin n × Fin n × Fin n × Fin n)) (h : linksOkB arcs L = true) :
    ∀ e ∈ L, LinkOk (digraphOf n arcs) e ∧ e.2.1 ∉ L.map Prod.fst ∧
      e.2.2.1 ∉ L.map Prod.fst := by
  intro e he
  have h1 := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Nat.beq_eq] at h1
  have hb : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    rw [← Bool.not_eq_true, Nat.beq_eq]
  simp only [hb, List.any_eq_false, Bool.or_eq_true, Nat.beq_eq, not_or] at h1
  obtain ⟨⟨⟨⟨⟨hall, f1, hf1, hf1a, hf1b⟩, f2, hf2, hf2a, hf2b⟩, hs1⟩, hs2⟩, hnot⟩ := h1
  refine ⟨⟨?_, ?_, ?_, ?_, fun h => hs1 (congrArg Fin.val h),
    fun h => hs2 (congrArg Fin.val h)⟩, ?_, ?_⟩
  · intro x hx
    rcases (hall _ hx).1 with (h | h) | h
    · exact absurd rfl h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  · intro y hy
    rcases (hall _ hy).2 with (h | h) | h
    · exact absurd rfl h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  · show ((e.2.1 : ℕ), (e.2.2.2.1 : ℕ)) ∈ arcs
    rw [← (Prod.ext hf1a hf1b : f1 = ((e.2.1 : ℕ), (e.2.2.2.1 : ℕ)))]
    exact hf1
  · show ((e.2.2.1 : ℕ), (e.2.2.2.2 : ℕ)) ∈ arcs
    rw [← (Prod.ext hf2a hf2b : f2 = ((e.2.2.1 : ℕ), (e.2.2.2.2 : ℕ)))]
    exact hf2
  · intro hm
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hm
    exact (hnot f hf).1 (by rw [hfe])
  · intro hm
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hm
    exact (hnot f hf).2 (by rw [hfe])

/-- **The acyclic-set bound** from link vertices and a packing of cycles. -/
theorem acyclic_card_le_of_links {n : ℕ} [NeZero n] (arcs : List (ℕ × ℕ))
    (L : List (Fin n × Fin n × Fin n × Fin n × Fin n))
    (hLB : linksOkB arcs L = true)
    (cycles : List (List (Fin n))) (hcyc : cycles.all (cycOk (digraphOf n arcs)) = true)
    (α : ℕ) (adj : List ℕ) (fuel : ℕ)
    (hchk : chkG [] n α adj fuel (cycles.map maskOf) (maskOf (L.map Prod.fst))
      (Nat.xor (2 ^ n - 1) (maskOf (L.map Prod.fst))) = true)
    (F : Finset (Fin n)) (hF : IsAcyclicSet (digraphOf n arcs) (F : Set (Fin n))) :
    F.card ≤ α := by
  obtain ⟨F', hF', hcard, hL'⟩ :=
    exists_acyclic_superset _ L (links_ok_of_linksOkB arcs L hLB) F hF
  have hcs : ∀ c ∈ cycles.map maskOf,
      IsCycleMask (fun F : Finset (Fin n) => IsAcyclicSet (digraphOf n arcs) (F : Set (Fin n))) c := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    exact isCycleMask_of_cycOk _ (List.all_eq_true.1 hcyc l hl)
  have hgood := chkG_sound _ [] α adj (by simp) fuel _ _ _ hcs hchk
  refine hcard.trans (hgood F' hF' ?_ ?_)
  · intro i hi
    rw [testBit_maskOf, decide_eq_true_eq, List.mem_map] at hi
    obtain ⟨e, he, rfl⟩ := hi
    exact hL' e he
  · intro i _
    by_cases h : (maskOf (L.map Prod.fst)).testBit i = true
    · exact Or.inl h
    · right
      rw [tb_xor, Nat.testBit_two_pow_sub_one]
      simp [i.2, h]

/-- A list in topological order certifies an acyclic set. -/
theorem acyclic_of_order {n : ℕ} (arcs : List (ℕ × ℕ)) (ord : List ℕ)
    (h : ∀ e ∈ arcs, e.1 ∈ ord → e.2 ∈ ord → ord.idxOf e.1 < ord.idxOf e.2) :
    IsAcyclicSet (digraphOf n arcs) {v | (v : ℕ) ∈ ord} :=
  acyclic_of_rank (digraphOf n arcs) (fun v => ord.idxOf (v : ℕ)) (fun _ _ hu hv huv =>
    h _ huv hu hv)

end HsLean
