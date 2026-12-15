import LplCerts.Peirce.Data

/-! Node checks 2136–3492 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange20 : ∀ i, 2136 ≤ i → i < 2467 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 2136 331 = true)

theorem pcRange21 : ∀ i, 2467 ≤ i → i < 2655 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 2467 188 = true)

theorem pcRange22 : ∀ i, 2655 ≤ i → i < 2893 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 2655 238 = true)

theorem pcRange23 : ∀ i, 2893 ≤ i → i < 3217 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 2893 324 = true)

theorem pcRange24 : ∀ i, 3217 ≤ i → i < 3493 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 3217 276 = true)

theorem pcSpan4 : ∀ i, 2136 ≤ i → i < 3493 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h2467 : i < 2467
  · exact pcRange20 i (by omega) h2467
  by_cases h2655 : i < 2655
  · exact pcRange21 i (by omega) h2655
  by_cases h2893 : i < 2893
  · exact pcRange22 i (by omega) h2893
  by_cases h3217 : i < 3217
  · exact pcRange23 i (by omega) h3217
  exact pcRange24 i (by omega) (by omega)

end Ant
