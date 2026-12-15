import LplCerts.Peirce.Data

/-! Node checks 15654–17491 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange61 : ∀ i, 15654 ≤ i → i < 15705 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 15654 51 = true)

theorem pcRange62 : ∀ i, 15705 ≤ i → i < 16205 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 15705 500 = true)

theorem pcRange63 : ∀ i, 16205 ≤ i → i < 16705 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 16205 500 = true)

theorem pcRange64 : ∀ i, 16705 ≤ i → i < 17205 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 16705 500 = true)

theorem pcRange65 : ∀ i, 17205 ≤ i → i < 17492 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 17205 287 = true)

theorem pcSpan12 : ∀ i, 15654 ≤ i → i < 17492 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h15705 : i < 15705
  · exact pcRange61 i (by omega) h15705
  by_cases h16205 : i < 16205
  · exact pcRange62 i (by omega) h16205
  by_cases h16705 : i < 16705
  · exact pcRange63 i (by omega) h16705
  by_cases h17205 : i < 17205
  · exact pcRange64 i (by omega) h17205
  exact pcRange65 i (by omega) (by omega)

end Ant
