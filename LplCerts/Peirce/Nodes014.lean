import LplCerts.Peirce.Data

/-! Node checks 19924–22457 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange71 : ∀ i, 19924 ≤ i → i < 20024 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 19924 100 = true)

theorem pcRange72 : ∀ i, 20024 ≤ i → i < 20524 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 20024 500 = true)

theorem pcRange73 : ∀ i, 20524 ≤ i → i < 21024 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 20524 500 = true)

theorem pcRange74 : ∀ i, 21024 ≤ i → i < 21524 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 21024 500 = true)

theorem pcRange75 : ∀ i, 21524 ≤ i → i < 21958 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 21524 434 = true)

theorem pcRange76 : ∀ i, 21958 ≤ i → i < 22458 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 21958 500 = true)

theorem pcSpan14 : ∀ i, 19924 ≤ i → i < 22458 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h20024 : i < 20024
  · exact pcRange71 i (by omega) h20024
  by_cases h20524 : i < 20524
  · exact pcRange72 i (by omega) h20524
  by_cases h21024 : i < 21024
  · exact pcRange73 i (by omega) h21024
  by_cases h21524 : i < 21524
  · exact pcRange74 i (by omega) h21524
  by_cases h21958 : i < 21958
  · exact pcRange75 i (by omega) h21958
  exact pcRange76 i (by omega) (by omega)

end Ant
