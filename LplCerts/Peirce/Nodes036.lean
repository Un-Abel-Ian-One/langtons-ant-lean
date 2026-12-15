import LplCerts.Peirce.Data

/-! Node checks 101999–106498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange240 : ∀ i, 101999 ≤ i → i < 102499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 101999 500 = true)

theorem pcRange241 : ∀ i, 102499 ≤ i → i < 102999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 102499 500 = true)

theorem pcRange242 : ∀ i, 102999 ≤ i → i < 103499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 102999 500 = true)

theorem pcRange243 : ∀ i, 103499 ≤ i → i < 103999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 103499 500 = true)

theorem pcRange244 : ∀ i, 103999 ≤ i → i < 104499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 103999 500 = true)

theorem pcRange245 : ∀ i, 104499 ≤ i → i < 104999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 104499 500 = true)

theorem pcRange246 : ∀ i, 104999 ≤ i → i < 105499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 104999 500 = true)

theorem pcRange247 : ∀ i, 105499 ≤ i → i < 105999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 105499 500 = true)

theorem pcRange248 : ∀ i, 105999 ≤ i → i < 106499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 105999 500 = true)

theorem pcSpan36 : ∀ i, 101999 ≤ i → i < 106499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h102499 : i < 102499
  · exact pcRange240 i (by omega) h102499
  by_cases h102999 : i < 102999
  · exact pcRange241 i (by omega) h102999
  by_cases h103499 : i < 103499
  · exact pcRange242 i (by omega) h103499
  by_cases h103999 : i < 103999
  · exact pcRange243 i (by omega) h103999
  by_cases h104499 : i < 104499
  · exact pcRange244 i (by omega) h104499
  by_cases h104999 : i < 104999
  · exact pcRange245 i (by omega) h104999
  by_cases h105499 : i < 105499
  · exact pcRange246 i (by omega) h105499
  by_cases h105999 : i < 105999
  · exact pcRange247 i (by omega) h105999
  exact pcRange248 i (by omega) (by omega)

end Ant
