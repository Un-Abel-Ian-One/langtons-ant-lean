import Lpl.Checker2

/-!
# Milestone 3: the ant checks a satisfiability proof (3 bits)

The formula `phi3 a b c = (a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ ¬c)`. A "proof that it is satisfiable" is
an assignment `(a, b, c)`. The ant checks it: the assignment is written into the grid as switch
cells (one set of cells per bit, black if the bit is `true`), and the ant's verdict is the
direction of the highway it finally runs away on.

**`checker3_spec`: for every assignment, the ant ends on a highway, and it runs north-west if
and only if the assignment satisfies `phi3`.**

The layout was produced by a compiler (a decision tree: bit `a` at the root, then `b`, then `c`;
`c` is written on several routes, including two cells for a U-turn), and all 8 inputs are
verified here.

Trust: the all-`false` input is checked by Lean's kernel. The others replay up to tens of
thousands of ant steps and use `native_decide`.
-/

set_option linter.style.native false

namespace Ant

/-- The formula being checked. -/
def phi3 (a b c : Bool) : Bool := (a || b) && (!a || c) && (!b || !c)

/-- Switch cells for bit `a` (black iff `a = true`). -/
def cells3A : Finset Pos := {(-41, -43)}

/-- Switch cells for bit `b` (black iff `b = true`). -/
def cells3B : Finset Pos := {(-61, -61), (24, -106)}

/-- Switch cells for bit `c` (black iff `c = true`). -/
def cells3C : Finset Pos := {(-116, 14), (26, -107), (97, -34)}

/-- The checker with the assignment `(a, b, c)` written into the grid. -/
def checker3 (a b c : Bool) : State :=
  seedWith ((if a then cells3A else ∅) ∪ (if b then cells3B else ∅) ∪ (if c then cells3C else ∅))

/-- The verdict "valid": the highway runs north-west. -/
def northWest : Pos := (-2, 2)

theorem checker3_cert_000 : Cert (checker3 false false false) 0 104 0 := by
  decide +kernel

theorem checker3_cert_001 : Cert (checker3 false false true) 2704 104 208 := by
  native_decide

theorem checker3_cert_010 : Cert (checker3 false true false) 8768 104 28 := by
  native_decide

theorem checker3_cert_011 : Cert (checker3 false true true) 13035 104 286 := by
  native_decide

theorem checker3_cert_100 : Cert (checker3 true false false) 2620 104 28 := by
  native_decide

theorem checker3_cert_101 : Cert (checker3 true false true) 16636 104 264 := by
  native_decide

theorem checker3_cert_110 : Cert (checker3 true true false) 8005 104 2 := by
  native_decide

theorem checker3_cert_111 : Cert (checker3 true true true) 10564 104 248 := by
  native_decide

/-- **The ant checks satisfiability proofs for `phi3`**: for every assignment the ant ends on a
highway, and that highway runs north-west if and only if the assignment satisfies the formula. -/
theorem checker3_spec (a b c : Bool) : ∃ T, IsHighway (checker3 a b c) T 104 ∧
    ((run (T + 104) (checker3 a b c)).pos - (run T (checker3 a b c)).pos = northWest ↔
      phi3 a b c = true) := by
  cases a <;> cases b <;> cases c
  · exact ⟨0, cert_sound checker3_cert_000, by decide +kernel⟩
  · exact ⟨2704, cert_sound checker3_cert_001, by native_decide⟩
  · exact ⟨8768, cert_sound checker3_cert_010, by native_decide⟩
  · exact ⟨13035, cert_sound checker3_cert_011, by native_decide⟩
  · exact ⟨2620, cert_sound checker3_cert_100, by native_decide⟩
  · exact ⟨16636, cert_sound checker3_cert_101, by native_decide⟩
  · exact ⟨8005, cert_sound checker3_cert_110, by native_decide⟩
  · exact ⟨10564, cert_sound checker3_cert_111, by native_decide⟩

end Ant
