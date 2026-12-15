import LplCerts.Peirce.Data

/-! Node checks 5964–7948 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange35 : ∀ i, 5964 ≤ i → i < 6464 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 5964 500 = true)

theorem pcRange36 : ∀ i, 6464 ≤ i → i < 6879 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 6464 415 = true)

theorem pcRange37 : ∀ i, 6879 ≤ i → i < 6949 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 6879 70 = true)

theorem pcRange38 : ∀ i, 6949 ≤ i → i < 7449 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 6949 500 = true)

theorem pcRange39 : ∀ i, 7449 ≤ i → i < 7949 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 7449 500 = true)

theorem pcSpan7 : ∀ i, 5964 ≤ i → i < 7949 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h6464 : i < 6464
  · exact pcRange35 i (by omega) h6464
  by_cases h6879 : i < 6879
  · exact pcRange36 i (by omega) h6879
  by_cases h6949 : i < 6949
  · exact pcRange37 i (by omega) h6949
  by_cases h7449 : i < 7449
  · exact pcRange38 i (by omega) h7449
  exact pcRange39 i (by omega) (by omega)

end Ant
