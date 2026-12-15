import LplCerts.Peirce.Data

/-! Node checks 7949–9474 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange40 : ∀ i, 7949 ≤ i → i < 8309 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 7949 360 = true)

theorem pcRange41 : ∀ i, 8309 ≤ i → i < 8442 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 8309 133 = true)

theorem pcRange42 : ∀ i, 8442 ≤ i → i < 8504 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 8442 62 = true)

theorem pcRange43 : ∀ i, 8504 ≤ i → i < 8975 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 8504 471 = true)

theorem pcRange44 : ∀ i, 8975 ≤ i → i < 9475 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 8975 500 = true)

theorem pcSpan8 : ∀ i, 7949 ≤ i → i < 9475 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h8309 : i < 8309
  · exact pcRange40 i (by omega) h8309
  by_cases h8442 : i < 8442
  · exact pcRange41 i (by omega) h8442
  by_cases h8504 : i < 8504
  · exact pcRange42 i (by omega) h8504
  by_cases h8975 : i < 8975
  · exact pcRange43 i (by omega) h8975
  exact pcRange44 i (by omega) (by omega)

end Ant
