import Lpl.ProofTypeCount

/-!
# What each part of a checker contributes to the path: the turn-count formula

For every compiled layout, the ant's turns come from two sources:

* a turn at the switch cell of each **true fact the checker consults**: each variable read on
  the decision path whose value is `true`;
* at most **one correction turn** at the end, on the constant bit, when the parity of those
  turns does not already match the verdict.

**`turns_formula`**: the number of turns on the route is the number of `true` answers on the
decision path, plus 1 exactly when the verdict differs from their parity.
`turns_le`: so the number of turns is that count or one more.

So an atomic piece of a checker (such as `B ⇒ A`) affects the rest of the path only through
the true facts it consults: their number flips the direction of every later leg when it is
odd, and adds to the turn count that G′ reads mod 4 (`Lpl/ProofTag.lean`).

Standard axioms only.
-/

namespace Ant

/-- The number of `true` answers on the decision path: the true facts the checker consults. -/
def BTree.trueFacts (t : BTree) (x : ℕ → Bool) : ℕ := (t.decisions x).count true

theorem decide_succ_odd (n : ℕ) : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  by_cases h : n % 2 = 1
  · simp [h, show ¬ ((n + 1) % 2 = 1) by omega]
  · simp [h, show (n + 1) % 2 = 1 by omega]

/-- **The turn-count formula**, for every subtree and every starting state of the compiler:
turns = true facts consulted + one correction exactly when the verdict differs from the parity
reached. -/
theorem path_length_formula (x : ℕ → Bool) (c : ℕ) (hc : x c = true) :
    ∀ (t : BTree) (par sw : Bool) (p : Pos) (acc ta tb : ℕ),
      ((compileL t par c sw p acc ta tb).1.path x sw p acc).1.length =
        t.trueFacts x +
          (if t.eval x = xor par (decide (t.trueFacts x % 2 = 1)) then 0 else 1)
  | .leaf b, par, sw, p, acc, ta, tb => by
    by_cases hb : b = par
    · simp [compileL, hb, DTree.path, BTree.trueFacts, BTree.decisions, BTree.eval]
    · simp [compileL, hb, DTree.path, BTree.trueFacts, BTree.decisions, BTree.eval, hc]
  | .br v lo hi, par, sw, p, acc, ta, tb => by
    simp only [compileL, DTree.path]
    cases hv : x v
    · simp only [Bool.false_eq_true, ite_false]
      rw [path_length_formula x c hc lo]
      simp only [BTree.trueFacts, BTree.decisions, BTree.eval, hv, Bool.false_eq_true, ite_false,
        List.count_cons, beq_iff_eq, add_zero]
      rfl
    · simp only [ite_true, List.length_cons]
      rw [path_length_formula x c hc hi]
      simp only [BTree.trueFacts, BTree.decisions, BTree.eval, hv, ite_true, List.count_cons,
        beq_self_eq_true]
      generalize hi.eval x = e
      rw [decide_succ_odd]
      by_cases hn : List.count true (hi.decisions x) % 2 = 1 <;> cases par <;> cases e <;>
        simp [hn]

/-- **The turn-count formula for a whole compiled checker.** -/
theorem turns_formula (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true) :
    (route t c x).1.length =
      t.trueFacts x + (if t.eval x = decide (t.trueFacts x % 2 = 1) then 0 else 1) := by
  rw [route, path_length_formula x c hc t false true 0 0 1 1, Bool.false_xor]

/-- The number of turns is the number of true facts consulted, or one more. -/
theorem turns_le (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true) :
    t.trueFacts x ≤ (route t c x).1.length ∧ (route t c x).1.length ≤ t.trueFacts x + 1 := by
  rw [turns_formula t c x hc]
  split_ifs <;> omega

/-- Example: the valid refutation consults 9 true facts (its 9 one-bits) and needs no
correction, so its route has 9 turns. -/
theorem refutation_turns :
    Res.resTree.trueFacts (encodeInput 21 Res.refutation) = 9 ∧
      (proofType Res.refutation).1.length = 9 := by
  decide +kernel

end Ant
