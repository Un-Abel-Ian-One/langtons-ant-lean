import Lpl.ProofTypes
import Mathlib.Data.Set.Card

/-!
# The resolution checker has exactly 78 proof types

A brute-force check over all 2²¹ inputs is out of reach for Lean's kernel, so the count is
proved structurally.

* `decisions t x`: the answers the decision tree `t` reads on input `x`, until it reaches a
  leaf. `leafPaths t`: the decision lists of all its leaves. Every input's decisions are one of
  them (`decisions_mem_leafPaths`).
* **`route_of_decisions`**: for **every** compiled layout, the route depends only on the
  decisions. Inputs that reach the same leaf of the tree take the same route.
* For the compact resolution checker, the tree has 78 leaves. For each, a representative proof
  reaches it, and the 78 routes are all different (`rep_decisions`, `rep_routes_nodup`, checked
  by the kernel).
* **`card_proofTypes`**: so the 2²¹ possible proofs have exactly 78 proof types.
* `accepted_types`, `rejected_by_step`: 4 types are accepted (one per valid refutation), and
  the 74 rejected types split 18, 28, 28 by the resolution step at which the proof first goes
  wrong.

Standard axioms only.
-/

namespace Ant

/-! ## Decisions and leaves -/

/-- The answers a decision tree reads on input `x`, until it reaches a leaf. -/
def BTree.decisions : BTree → (ℕ → Bool) → List Bool
  | .leaf _, _ => []
  | .br v lo hi, x => if x v then true :: hi.decisions x else false :: lo.decisions x

/-- The decision lists of all leaves. -/
def BTree.leafPaths : BTree → List (List Bool)
  | .leaf _ => [[]]
  | .br _ lo hi => lo.leafPaths.map (false :: ·) ++ hi.leafPaths.map (true :: ·)

theorem decisions_mem_leafPaths (x : ℕ → Bool) : ∀ t : BTree, t.decisions x ∈ t.leafPaths
  | .leaf _ => by simp [BTree.decisions, BTree.leafPaths]
  | .br v lo hi => by
    simp only [BTree.decisions, BTree.leafPaths, List.mem_append, List.mem_map]
    cases x v
    · exact Or.inl ⟨_, decisions_mem_leafPaths x lo, rfl⟩
    · exact Or.inr ⟨_, decisions_mem_leafPaths x hi, rfl⟩

/-- **The route depends only on the decisions**, for every compiled layout. -/
theorem path_of_decisions (c : ℕ) (x y : ℕ → Bool) (hx : x c = true) (hy : y c = true) :
    ∀ (t : BTree) (par sw : Bool) (p : Pos) (acc ta tb : ℕ), t.decisions x = t.decisions y →
      (compileL t par c sw p acc ta tb).1.path x sw p acc =
        (compileL t par c sw p acc ta tb).1.path y sw p acc
  | .leaf b, par, sw, p, acc, ta, tb, _ => by
    by_cases hb : b = par
    · simp [compileL, hb, DTree.path]
    · simp [compileL, hb, DTree.path, hx, hy]
  | .br v lo hi, par, sw, p, acc, ta, tb, h => by
    simp only [BTree.decisions] at h
    have hv : x v = y v := by
      cases hxv : x v <;> cases hyv : y v <;> simp_all
    simp only [compileL, DTree.path]
    rw [hv]
    cases hyv : y v
    · rw [hxv_eq_false hv hyv] at h
      simp only [hyv, Bool.false_eq_true, ite_false, List.cons.injEq, true_and] at h ⊢
      exact path_of_decisions c x y hx hy lo _ _ _ _ _ _ h
    · simp only [hv, hyv, ite_true, List.cons.injEq, true_and] at h ⊢
      rw [path_of_decisions c x y hx hy hi _ _ _ _ _ _ h]
where
  hxv_eq_false {a b : Bool} (h : a = b) (hb : b = false) : a = false := h.trans hb

theorem route_of_decisions (t : BTree) (c : ℕ) (x y : ℕ → Bool) (hx : x c = true)
    (hy : y c = true) (h : t.decisions x = t.decisions y) : route t c x = route t c y :=
  path_of_decisions c x y hx hy t false true 0 0 1 1 h

/-! ## The resolution checker -/

/-- A proof from a list of bits (missing bits are `0`). -/
def ofList (l : List Bool) : Fin 21 → Bool := fun i => l.getD i false

/-- The leaves of the checker's tree. -/
def resLeaves : List (List Bool) := Res.resTree.leafPaths

theorem resLeaves_length : resLeaves.length = 78 := by decide +kernel

/-- Each leaf is reached by its representative proof. -/
theorem rep_decisions : ∀ l ∈ resLeaves, Res.resTree.decisions (encodeInput 21 (ofList l)) = l := by
  decide +kernel

/-- The 78 representatives have 78 different routes. -/
theorem rep_routes_nodup : (resLeaves.map fun l => proofType (ofList l)).Nodup := by
  decide +kernel

/-- Every proof has the proof type of one of the representatives. -/
theorem proofType_eq_rep (bits : Fin 21 → Bool) :
    ∃ l ∈ resLeaves, proofType bits = proofType (ofList l) := by
  have hm := decisions_mem_leafPaths (encodeInput 21 bits) Res.resTree
  refine ⟨_, hm, ?_⟩
  exact route_of_decisions _ _ _ _ (by simp [encodeInput]) (by simp [encodeInput])
    (rep_decisions _ hm).symm

/-- **The 2²¹ possible proofs have exactly 78 proof types.** -/
theorem card_proofTypes : (Set.range proofType).ncard = 78 := by
  have e : Set.range proofType = ↑(resLeaves.map fun l => proofType (ofList l)).toFinset := by
    ext r
    rw [Set.mem_range, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨bits, rfl⟩
      obtain ⟨l, hl, he⟩ := proofType_eq_rep bits
      exact ⟨l, hl, he.symm⟩
    · rintro ⟨l, _, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup rep_routes_nodup, List.length_map,
    resLeaves_length]

/-- **4 proof types are accepted**, one for each valid refutation. -/
theorem accepted_types :
    (resLeaves.filter fun l => Res.resTree.eval (encodeInput 21 (ofList l))).length = 4 := by
  decide +kernel

/-- **The 74 rejected proof types, by the resolution step where the proof first goes wrong**
(bits 0–6 are step 1, 7–13 step 2, 14–20 step 3): 18, 28 and 28. -/
theorem rejected_by_step :
    (resLeaves.filter fun l => !Res.resTree.eval (encodeInput 21 (ofList l)) &&
        (l.length - 1) / 7 == 0).length = 18 ∧
      (resLeaves.filter fun l => !Res.resTree.eval (encodeInput 21 (ofList l)) &&
        (l.length - 1) / 7 == 1).length = 28 ∧
      (resLeaves.filter fun l => !Res.resTree.eval (encodeInput 21 (ofList l)) &&
        (l.length - 1) / 7 == 2).length = 28 := by
  decide +kernel

end Ant
