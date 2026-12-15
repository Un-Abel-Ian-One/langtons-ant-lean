import LplCerts.Peirce.Data

/-! Node checks 118499–120540 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange273 : ∀ i, 118499 ≤ i → i < 118999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 118499 500 = true)

theorem pcRange274 : ∀ i, 118999 ≤ i → i < 119499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 118999 500 = true)

theorem pcRange275 : ∀ i, 119499 ≤ i → i < 119999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 119499 500 = true)

theorem pcRange276 : ∀ i, 119999 ≤ i → i < 120499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 119999 500 = true)

theorem pcRange277 : ∀ i, 120499 ≤ i → i < 120541 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 120499 42 = true)

theorem pcSpan40 : ∀ i, 118499 ≤ i → i < 120541 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h118999 : i < 118999
  · exact pcRange273 i (by omega) h118999
  by_cases h119499 : i < 119499
  · exact pcRange274 i (by omega) h119499
  by_cases h119999 : i < 119999
  · exact pcRange275 i (by omega) h119999
  by_cases h120499 : i < 120499
  · exact pcRange276 i (by omega) h120499
  exact pcRange277 i (by omega) (by omega)

end Ant
