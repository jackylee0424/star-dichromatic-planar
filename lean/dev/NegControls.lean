import HsLean.Main

/-!
Negative controls: each certificate check *rejects* a corrupted certificate, so the checks are
not vacuous. Run after a build, from `lean/`:
`lake env lean --tstack=4000000 dev/NegControls.lean`.
-/

open HsLean HsLean.H1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The start node of the final check: all 16 link vertices kept, the rest undecided. -/
def lm : Nat := maskOf (links.map Prod.fst)

-- the real check succeeds ...
example : chkG [] 56 44 adjMasks 1 (packCycles.map maskOf) lm (Nat.xor (2 ^ 56 - 1) lm) = true := by
  decide +kernel
-- ... but not with threshold 43
example : chkG [] 56 43 adjMasks 1 (packCycles.map maskOf) lm (Nat.xor (2 ^ 56 - 1) lm) = false := by
  decide +kernel
-- ... nor with one packing cycle dropped
example : chkG [] 56 44 adjMasks 1 ((packCycles.eraseIdx 0).map maskOf) lm
    (Nat.xor (2 ^ 56 - 1) lm) = false := by
  decide +kernel
-- and "every acyclic set has at most 43 vertices" is false (one has 44)
example : ¬ ∀ F : Finset (Fin 56), IsAcyclicSet D (F : Set (Fin 56)) → F.card ≤ 43 := by
  intro h
  obtain ⟨F, hF, hc⟩ := max_acyclic
  have := h F hF
  omega

-- corrupted link data: out-neighbours swapped (32 → 33 is not an arc), a wrong in-neighbour,
-- and an in-neighbour that is itself listed as a link vertex
example : linksOkB arcs ((0, 32, 41, 33, 38) :: links.tail) = false := by decide +kernel
example : linksOkB arcs ((0, 33, 41, 38, 33) :: links.tail) = false := by decide +kernel
example : linksOkB arcs (links ++ [(32, 3, 55, 38, 0)]) = false := by decide +kernel
-- the uncorrupted list passes
example : linksOkB arcs links = true := by decide +kernel

-- digirth: 6 passes, 7 fails (there are directed 6-cycles)
example : girthOk 56 6 outMasks = true := by decide +kernel
example : girthOk 56 7 outMasks = false := by decide +kernel

-- bad cycle lists: not closed, a repeated vertex, empty
example : cycOk D [6, 16, 5] = false := by decide +kernel
example : cycOk D [6, 16, 5, 17, 13, 18, 6] = false := by decide +kernel
example : cycOk D [] = false := by decide +kernel
example : cycOk D [6, 16, 5, 17, 13, 18] = true := by decide +kernel

-- a corrupted drawing (vertices 0 and 55 swapped): the separation check fails
example : ¬ (∀ e ∈ arcs, ∀ f ∈ arcs, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    let p := fun i : ℕ => pos (if i = 0 then 55 else if i = 55 then 0 else i)
    SepZ (p e.1) (p e.2) (p f.1) (p f.2)) := by
  decide +kernel

-- the maximum acyclic set plus one more vertex is not in topological order
example : ¬ (∀ e ∈ arcs, e.1 ∈ maxAcyclic ++ [18] → e.2 ∈ maxAcyclic ++ [18] →
    (maxAcyclic ++ [18]).idxOf e.1 < (maxAcyclic ++ [18]).idxOf e.2) := by
  decide +kernel

-- equality graph `E4`: recolouring vertex 0 breaks the colour-class certificate
example : ¬ (∀ j : Fin 3, (∀ v : Fin 12,
    ((if v = 0 then (E4.col v + 1) else E4.col v)).val ≠ j.val →
      v.val ∈ E4.classOrders.getD j.val [])) := by
  decide +kernel

-- the numbers: `14/11 > 5/4`, but `14/11 < 4/3`, so `H_1` says nothing about `g = 5`
example : (5 / 4 : ℚ) < 14 / 11 ∧ (14 / 11 : ℚ) < 4 / 3 := by norm_num
example : ¬ (fracDichromatic D ≤ 5 / 4) := by
  intro h
  have := fracDichromatic_ge
  norm_num at this
  linarith
