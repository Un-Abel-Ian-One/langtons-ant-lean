import LplCerts.Peirce.Data

/-! Node checks 17492–19923 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange66 : ∀ i, 17492 ≤ i → i < 17992 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 17492 500 = true)

theorem pcRange67 : ∀ i, 17992 ≤ i → i < 18492 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 17992 500 = true)

theorem pcRange68 : ∀ i, 18492 ≤ i → i < 18992 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 18492 500 = true)

theorem pcRange69 : ∀ i, 18992 ≤ i → i < 19454 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 18992 462 = true)

theorem pcRange70 : ∀ i, 19454 ≤ i → i < 19924 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 19454 470 = true)

theorem pcSpan13 : ∀ i, 17492 ≤ i → i < 19924 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h17992 : i < 17992
  · exact pcRange66 i (by omega) h17992
  by_cases h18492 : i < 18492
  · exact pcRange67 i (by omega) h18492
  by_cases h18992 : i < 18992
  · exact pcRange68 i (by omega) h18992
  by_cases h19454 : i < 19454
  · exact pcRange69 i (by omega) h19454
  exact pcRange70 i (by omega) (by omega)

end Ant
