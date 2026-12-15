import LplCerts.Peirce.Data

/-! Node checks 3493–4616 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange25 : ∀ i, 3493 ≤ i → i < 3573 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 3493 80 = true)

theorem pcRange26 : ∀ i, 3573 ≤ i → i < 3837 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 3573 264 = true)

theorem pcRange27 : ∀ i, 3837 ≤ i → i < 4225 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 3837 388 = true)

theorem pcRange28 : ∀ i, 4225 ≤ i → i < 4492 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 4225 267 = true)

theorem pcRange29 : ∀ i, 4492 ≤ i → i < 4617 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 4492 125 = true)

theorem pcSpan5 : ∀ i, 3493 ≤ i → i < 4617 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h3573 : i < 3573
  · exact pcRange25 i (by omega) h3573
  by_cases h3837 : i < 3837
  · exact pcRange26 i (by omega) h3837
  by_cases h4225 : i < 4225
  · exact pcRange27 i (by omega) h4225
  by_cases h4492 : i < 4492
  · exact pcRange28 i (by omega) h4492
  exact pcRange29 i (by omega) (by omega)

end Ant
