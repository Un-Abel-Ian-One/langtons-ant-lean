import LplCerts.Peirce.Data

/-! Node checks 72499–76998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange181 : ∀ i, 72499 ≤ i → i < 72999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 72499 500 = true)

theorem pcRange182 : ∀ i, 72999 ≤ i → i < 73499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 72999 500 = true)

theorem pcRange183 : ∀ i, 73499 ≤ i → i < 73999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 73499 500 = true)

theorem pcRange184 : ∀ i, 73999 ≤ i → i < 74499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 73999 500 = true)

theorem pcRange185 : ∀ i, 74499 ≤ i → i < 74999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 74499 500 = true)

theorem pcRange186 : ∀ i, 74999 ≤ i → i < 75499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 74999 500 = true)

theorem pcRange187 : ∀ i, 75499 ≤ i → i < 75999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 75499 500 = true)

theorem pcRange188 : ∀ i, 75999 ≤ i → i < 76499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 75999 500 = true)

theorem pcRange189 : ∀ i, 76499 ≤ i → i < 76999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 76499 500 = true)

theorem pcSpan29 : ∀ i, 72499 ≤ i → i < 76999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h72999 : i < 72999
  · exact pcRange181 i (by omega) h72999
  by_cases h73499 : i < 73499
  · exact pcRange182 i (by omega) h73499
  by_cases h73999 : i < 73999
  · exact pcRange183 i (by omega) h73999
  by_cases h74499 : i < 74499
  · exact pcRange184 i (by omega) h74499
  by_cases h74999 : i < 74999
  · exact pcRange185 i (by omega) h74999
  by_cases h75499 : i < 75499
  · exact pcRange186 i (by omega) h75499
  by_cases h75999 : i < 75999
  · exact pcRange187 i (by omega) h75999
  by_cases h76499 : i < 76499
  · exact pcRange188 i (by omega) h76499
  exact pcRange189 i (by omega) (by omega)

end Ant
