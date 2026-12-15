import LplCerts.Peirce.Data

/-! Node checks 56003–59998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange148 : ∀ i, 56003 ≤ i → i < 56503 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 56003 500 = true)

theorem pcRange149 : ∀ i, 56503 ≤ i → i < 57003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 56503 500 = true)

theorem pcRange150 : ∀ i, 57003 ≤ i → i < 57503 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 57003 500 = true)

theorem pcRange151 : ∀ i, 57503 ≤ i → i < 57999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 57503 496 = true)

theorem pcRange152 : ∀ i, 57999 ≤ i → i < 58499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 57999 500 = true)

theorem pcRange153 : ∀ i, 58499 ≤ i → i < 58999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 58499 500 = true)

theorem pcRange154 : ∀ i, 58999 ≤ i → i < 59499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 58999 500 = true)

theorem pcRange155 : ∀ i, 59499 ≤ i → i < 59999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 59499 500 = true)

theorem pcSpan25 : ∀ i, 56003 ≤ i → i < 59999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h56503 : i < 56503
  · exact pcRange148 i (by omega) h56503
  by_cases h57003 : i < 57003
  · exact pcRange149 i (by omega) h57003
  by_cases h57503 : i < 57503
  · exact pcRange150 i (by omega) h57503
  by_cases h57999 : i < 57999
  · exact pcRange151 i (by omega) h57999
  by_cases h58499 : i < 58499
  · exact pcRange152 i (by omega) h58499
  by_cases h58999 : i < 58999
  · exact pcRange153 i (by omega) h58999
  by_cases h59499 : i < 59499
  · exact pcRange154 i (by omega) h59499
  exact pcRange155 i (by omega) (by omega)

end Ant
