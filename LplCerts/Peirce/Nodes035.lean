import LplCerts.Peirce.Data

/-! Node checks 97999–101998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange232 : ∀ i, 97999 ≤ i → i < 98499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 97999 500 = true)

theorem pcRange233 : ∀ i, 98499 ≤ i → i < 98999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 98499 500 = true)

theorem pcRange234 : ∀ i, 98999 ≤ i → i < 99499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 98999 500 = true)

theorem pcRange235 : ∀ i, 99499 ≤ i → i < 99999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 99499 500 = true)

theorem pcRange236 : ∀ i, 99999 ≤ i → i < 100499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 99999 500 = true)

theorem pcRange237 : ∀ i, 100499 ≤ i → i < 100999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 100499 500 = true)

theorem pcRange238 : ∀ i, 100999 ≤ i → i < 101499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 100999 500 = true)

theorem pcRange239 : ∀ i, 101499 ≤ i → i < 101999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 101499 500 = true)

theorem pcSpan35 : ∀ i, 97999 ≤ i → i < 101999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h98499 : i < 98499
  · exact pcRange232 i (by omega) h98499
  by_cases h98999 : i < 98999
  · exact pcRange233 i (by omega) h98999
  by_cases h99499 : i < 99499
  · exact pcRange234 i (by omega) h99499
  by_cases h99999 : i < 99999
  · exact pcRange235 i (by omega) h99999
  by_cases h100499 : i < 100499
  · exact pcRange236 i (by omega) h100499
  by_cases h100999 : i < 100999
  · exact pcRange237 i (by omega) h100999
  by_cases h101499 : i < 101499
  · exact pcRange238 i (by omega) h101499
  exact pcRange239 i (by omega) (by omega)

end Ant
