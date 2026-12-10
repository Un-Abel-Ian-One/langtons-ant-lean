import Lpl.Seed

/-!
# Milestone 1 of "the ant as a proof checker": a one-bit checker

The "proof" is a single bit, written as the colour of one cell, the **switch cell**
`(-41, -43)`, placed in the path of the seed's highway. The verdict is the direction of the
highway the ant finally runs away on:

* bit `false` (switch white): the highway continues **south-west**, shift `(-2, -2)`;
* bit `true`  (switch black): after a short collision the ant settles onto a highway going
  **south-east**, shift `(2, -2)`, certified from step 2598.

Main theorem: `checker1_spec`.

Trust: the bit-`false` case is checked by Lean's kernel. The bit-`true` case replays about
2,700 ant steps over ~300 black cells. The kernel takes well over 10 minutes for that, so
those two checks use `native_decide`, which also trusts Lean's compiler. They show up in
`#print axioms checker1_spec`.
-/

-- Two checks below use `native_decide` deliberately; see the note above.
set_option linter.style.native false

namespace Ant

/-- The seed's pattern with some extra black cells. -/
def seedWith (extra : Finset Pos) : State := { seed with black := seed.black ∪ extra }

/-- The switch cell: one black cell here turns the highway. -/
def switchCell : Pos := (-41, -43)

/-- The one-bit checker: the proof bit is the colour of the switch cell. -/
def checker1 (b : Bool) : State := seedWith (if b then {switchCell} else ∅)

theorem checker1_false_cert : Cert (checker1 false) 0 104 0 := by decide +kernel

theorem checker1_true_cert : Cert (checker1 true) 2598 104 24 := by native_decide

/-- **The one-bit checker works**: the ant always ends on a highway, and the highway runs
south-east exactly when the proof bit is `true`. -/
theorem checker1_spec (b : Bool) : ∃ T, IsHighway (checker1 b) T 104 ∧
    (run (T + 104) (checker1 b)).pos - (run T (checker1 b)).pos =
      if b then ((2, -2) : Pos) else (-2, -2) := by
  cases b
  · exact ⟨0, cert_sound checker1_false_cert, by decide +kernel⟩
  · exact ⟨2598, cert_sound checker1_true_cert, by native_decide⟩

end Ant
