import Lpl.Checker1

/-!
# Milestone 2: composition, a two-level decision tree

Gadgets compose: the output of one (a highway leaving in a direction that depends on the
first bit) is the input of the next.

* Bit `a` is the cell `(-41, -43)`, the switch from `Checker1`. White: the highway goes
  on south-west. Black: it turns south-east.
* Bit `b` is written **twice**, once on each route, because the ant takes only one of
  them:
  * on the south-west route, at `(-122, -122)`: the switch `(-42, -42)` slid 40 periods
    along the highway. That it still works is an instance of the locality lemma
    `ShiftedCopy.run`: a highway repeats exactly, so a gadget can be moved along it;
  * on the south-east route, at `(25, -111)`.

The result (`tree2_spec`): the final highway's shift is `(±2, ±2)`, with the east/west sign
giving bit `a` and the north/south sign giving bit `b`. **The direction spells out both
input bits**, so by choosing which directions mean "valid", the ant computes any function
of two bits (`tree2_computes`).

Trust: the `a = b = false` case is checked by Lean's kernel. The other three replay
2,700–15,000 ant steps, too slow for the kernel on this hardware, and use `native_decide`.
-/

set_option linter.style.native false

namespace Ant

def bitA : Pos := (-41, -43)
def bitB_SW : Pos := (-122, -122)
def bitB_SE : Pos := (25, -111)

/-- The two-level tree with input bits `a` and `b` (bit `b` written on both routes). -/
def tree2 (a b : Bool) : State :=
  seedWith ((if a then {bitA} else ∅) ∪ (if b then {bitB_SW, bitB_SE} else ∅))

/-- The highway direction for inputs `a`, `b`: east iff `a`, north iff `b`. -/
def dir2 (a b : Bool) : Pos := (if a then 2 else -2, if b then 2 else -2)

theorem tree2_ff_cert : Cert (tree2 false false) 0 104 0 := by decide +kernel
theorem tree2_ft_cert : Cert (tree2 false true) 14910 104 116 := by native_decide
theorem tree2_tf_cert : Cert (tree2 true false) 2598 104 24 := by native_decide
theorem tree2_tt_cert : Cert (tree2 true true) 10943 104 2 := by native_decide

/-- **The two-level tree works**: for every input, the ant ends on a highway whose
direction is `dir2 a b`. -/
theorem tree2_spec (a b : Bool) : ∃ T, IsHighway (tree2 a b) T 104 ∧
    (run (T + 104) (tree2 a b)).pos - (run T (tree2 a b)).pos = dir2 a b := by
  cases a <;> cases b
  · exact ⟨0, cert_sound tree2_ff_cert, by decide +kernel⟩
  · exact ⟨14910, cert_sound tree2_ft_cert, by native_decide⟩
  · exact ⟨2598, cert_sound tree2_tf_cert, by native_decide⟩
  · exact ⟨10943, cert_sound tree2_tt_cert, by native_decide⟩

/-- The direction determines the inputs: different inputs give different highways. -/
theorem dir2_injective {a b a' b' : Bool} (h : dir2 a b = dir2 a' b') : a = a' ∧ b = b' := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [dir2]

/-- **The tree computes any function of two bits**: for any `f`, reading "valid" off
the final direction gives `f a b`. -/
theorem tree2_computes (f : Bool → Bool → Bool) (a b : Bool) :
    ∃ T, IsHighway (tree2 a b) T 104 ∧
      ∀ a' b', (run (T + 104) (tree2 a b)).pos - (run T (tree2 a b)).pos = dir2 a' b' →
        f a' b' = f a b := by
  obtain ⟨T, hH, hdir⟩ := tree2_spec a b
  refine ⟨T, hH, fun a' b' h => ?_⟩
  obtain ⟨rfl, rfl⟩ := dir2_injective (h.symm.trans hdir)
  rfl

end Ant
