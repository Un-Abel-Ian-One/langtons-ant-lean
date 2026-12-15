import LplCerts.Peirce.Data

/-! Node checks 114499–118498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange265 : ∀ i, 114499 ≤ i → i < 114999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 114499 500 = true)

theorem pcRange266 : ∀ i, 114999 ≤ i → i < 115499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 114999 500 = true)

theorem pcRange267 : ∀ i, 115499 ≤ i → i < 115999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 115499 500 = true)

theorem pcRange268 : ∀ i, 115999 ≤ i → i < 116499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 115999 500 = true)

theorem pcRange269 : ∀ i, 116499 ≤ i → i < 116999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 116499 500 = true)

theorem pcRange270 : ∀ i, 116999 ≤ i → i < 117499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 116999 500 = true)

theorem pcRange271 : ∀ i, 117499 ≤ i → i < 117999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 117499 500 = true)

theorem pcRange272 : ∀ i, 117999 ≤ i → i < 118499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 117999 500 = true)

theorem pcSpan39 : ∀ i, 114499 ≤ i → i < 118499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h114999 : i < 114999
  · exact pcRange265 i (by omega) h114999
  by_cases h115499 : i < 115499
  · exact pcRange266 i (by omega) h115499
  by_cases h115999 : i < 115999
  · exact pcRange267 i (by omega) h115999
  by_cases h116499 : i < 116499
  · exact pcRange268 i (by omega) h116499
  by_cases h116999 : i < 116999
  · exact pcRange269 i (by omega) h116999
  by_cases h117499 : i < 117499
  · exact pcRange270 i (by omega) h117499
  by_cases h117999 : i < 117999
  · exact pcRange271 i (by omega) h117999
  exact pcRange272 i (by omega) (by omega)

end Ant
