/-!
# Kernel-evaluated checkers (core Lean only, no Mathlib)

Copied from `lean/GwFvs/Defs.lean` of the planar-fvs-lp-gap repository (`chkG` and its helpers,
unchanged), plus `girthOk` for the digirth bound. This file only defines functions; their
soundness is `HsLean.chkG_sound` (`HsLean/CheckSound.lean`) and `HsLean.digirthGE_of_girthOk`
(`HsLean/Acyclic.lean`).

Vertex sets of `Fin n` are bit masks (`Nat`); bit `i` of `m` is `m.testBit i`. The checker is
written with the primitive operations `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`,
`Nat.shiftRight`, `Nat.beq`, `Nat.ble`, `Nat.add`, `Nat.mod`, `Nat.div`, which the kernel
evaluates with GMP acceleration.

`chkG front n D adj fuel cs inM und` checks that every acyclic vertex set `F` (here: inducing
an acyclic subdigraph; the checker only uses that every listed cycle mask meets `F`'s complement) with
`inM ⊆ F ⊆ inM ∪ und` has at most `D` vertices:
* `inM` holds the vertices decided to be in `F`, `und` the undecided ones;
* `cs` is a list of bit masks of cycles of the graph;
* a node succeeds if `(inM, und)` is listed in `front` (proved separately), or a listed cycle
  lies inside `inM` (no such `F` exists), or `|inM ∪ und| ≤ D + k`, where `k` is the size of a
  greedy packing of listed cycles inside `inM ∪ und` whose undecided parts are pairwise
  disjoint (each of them must lose an undecided vertex);
* otherwise it branches on one undecided vertex `v` of a listed cycle: `v ∈ F` or `v ∉ F`.
The choice of the cycle and of `v` (`pickV`, `adjMasks`) only affects the running time, never
soundness.
-/

namespace HsLean

/-- The number of set bits of `m` among bits `0, …, k-1`. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => Nat.add (Nat.mod m 2) (popc k (Nat.div m 2))

/-- The masks `c` in the list with `c ⊆ tot`. -/
def filterSub (tot : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if Nat.beq (Nat.land c tot) c then c :: filterSub tot cs else filterSub tot cs

/-- Some mask `c` in the list has `c ⊆ m`. -/
def anySub (m : Nat) : List Nat → Bool
  | [] => false
  | c :: cs => if Nat.beq (Nat.land c m) c then true else anySub m cs

/-- Greedy packing: the number of masks in the list whose undecided parts (`c ∩ und`) are
pairwise disjoint, scanning in order; `used` collects the undecided parts taken so far. -/
def pack (und : Nat) : List Nat → Nat → Nat → Nat
  | [], _, k => k
  | c :: cs, used, k =>
    if Nat.beq (Nat.land (Nat.land c und) used) 0 then
      pack und cs (Nat.lor used (Nat.land c und)) (Nat.succ k)
    else pack und cs used k

/-- Branching vertex (heuristic): among the bits of `r`, the first one of maximum degree into
`tot`; `adj` lists the neighbourhood masks of vertices `i, i+1, …`. -/
def pickV (n tot r : Nat) : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, v => v
  | a :: as, i, b, v =>
    if Nat.beq (Nat.land (Nat.shiftRight r i) 1) 1 then
      if Nat.ble b (popc n (Nat.land a tot)) then
        pickV n tot r as (Nat.succ i) (Nat.succ (popc n (Nat.land a tot))) i
      else pickV n tot r as (Nat.succ i) b v
    else pickV n tot r as (Nat.succ i) b v

/-- `r` has at most one set bit. -/
def single (r : Nat) : Bool := Nat.beq (Nat.land r (Nat.sub r 1)) 0

/-- `r` has at most two set bits. -/
def pair (r : Nat) : Bool := single (Nat.land r (Nat.sub r 1))

/-- The elements of the list satisfying `p`. -/
def filterP (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | c :: cs => if p c then c :: filterP p cs else filterP p cs

/-- `(a, b)` occurs in the list. -/
def memFront (a b : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | p :: ps => if Nat.beq p.1 a then (if Nat.beq p.2 b then true else memFront a b ps)
      else memFront a b ps

/-- The cycle to branch on: one with a single undecided vertex, else one with two, else the
first listed one inside the current set. -/
def pickC : List Nat → List Nat → List Nat → Option Nat
  | c :: _, _, _ => some c
  | [], c :: _, _ => some c
  | [], [], c :: _ => some c
  | [], [], [] => none

/-- The branch and bound (see the module docstring). -/
def chkG (front : List (Nat × Nat)) (n D : Nat) (adj : List Nat) :
    Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, cs, inM, und =>
    if memFront inM und front then true else
    let tot := Nat.lor inM und
    let ins := filterSub tot cs
    if anySub inM ins then true
    else
      let s1 := filterP (fun c => single (Nat.land c und)) ins
      let s2 := filterP (fun c => pair (Nat.land c und)) ins
      if Nat.ble (popc n tot) (Nat.add D (pack und (s1 ++ s2 ++ ins) 0 0)) then true
      else
        match pickC s1 s2 ins with
        | none => false
        | some c =>
          let b := Nat.shiftLeft 1 (pickV n tot (Nat.land c und) adj 0 0 0)
          chkG front n D adj fuel ins (Nat.lor inM b) (Nat.xor und b) &&
            chkG front n D adj fuel ins inM (Nat.xor und b)

/-- The bit mask of a list of vertices. -/
def maskOf {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | v :: l => Nat.lor (Nat.shiftLeft 1 v.val) (maskOf l)

/-- The link-vertex hypotheses (`HsLean.LinkOk`, `HsLean/Acyclic.lean`) for every listed
`(s, a1, a2, b1, b2)`, as a Boolean over the arc list: every arc into `s` comes from `a1` or
`a2`, every arc out of `s` goes to `b1` or `b2`, `a1 → b1` and `a2 → b2` are arcs,
`a1, a2 ≠ s`, and no `a_i` is itself listed. -/
def linksOkB {n : Nat} (arcs : List (Nat × Nat)) (L : List (Fin n × Fin n × Fin n × Fin n × Fin n)) :
    Bool :=
  L.all fun e =>
    arcs.all (fun f => (!(Nat.beq f.2 e.1.val) || Nat.beq f.1 e.2.1.val || Nat.beq f.1 e.2.2.1.val) &&
      (!(Nat.beq f.1 e.1.val) || Nat.beq f.2 e.2.2.2.1.val || Nat.beq f.2 e.2.2.2.2.val)) &&
    arcs.any (fun f => Nat.beq f.1 e.2.1.val && Nat.beq f.2 e.2.2.2.1.val) &&
    arcs.any (fun f => Nat.beq f.1 e.2.2.1.val && Nat.beq f.2 e.2.2.2.2.val) &&
    !(Nat.beq e.2.1.val e.1.val) && !(Nat.beq e.2.2.1.val e.1.val) &&
    !(L.any fun f => Nat.beq f.1.val e.2.1.val || Nat.beq f.1.val e.2.2.1.val)

/-- One step of the out-neighbourhood map on bit masks: the union of `outM[i]` over the set
bits `i` of `M` (scanning `outM` from index `i`). -/
def stepAux (M : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, a :: as => Nat.lor (if Nat.testBit M i then a else 0) (stepAux M (Nat.succ i) as)

/-- `t` steps of the out-neighbourhood map. -/
def iterStep (outM : List Nat) : Nat → Nat → Nat
  | 0, M => M
  | t + 1, M => iterStep outM t (stepAux M 0 outM)

/-- No vertex `v < n` returns to itself by a directed walk of length `1, …, g-1`. -/
def girthOk (n g : Nat) (outM : List Nat) : Bool :=
  (List.range n).all fun v =>
    (List.range (g - 1)).all fun t => !(Nat.testBit (iterStep outM (t + 1) (Nat.shiftLeft 1 v)) v)

end HsLean
