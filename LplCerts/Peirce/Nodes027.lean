import LplCerts.Peirce.Data

/-! Node checks 63999–67998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange164 : ∀ i, 63999 ≤ i → i < 64499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 63999 500 = true)

theorem pcRange165 : ∀ i, 64499 ≤ i → i < 64999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 64499 500 = true)

theorem pcRange166 : ∀ i, 64999 ≤ i → i < 65499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 64999 500 = true)

theorem pcRange167 : ∀ i, 65499 ≤ i → i < 65999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 65499 500 = true)

theorem pcRange168 : ∀ i, 65999 ≤ i → i < 66499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 65999 500 = true)

theorem pcRange169 : ∀ i, 66499 ≤ i → i < 66999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 66499 500 = true)

theorem pcRange170 : ∀ i, 66999 ≤ i → i < 67499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 66999 500 = true)

theorem pcRange171 : ∀ i, 67499 ≤ i → i < 67999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 67499 500 = true)

theorem pcSpan27 : ∀ i, 63999 ≤ i → i < 67999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h64499 : i < 64499
  · exact pcRange164 i (by omega) h64499
  by_cases h64999 : i < 64999
  · exact pcRange165 i (by omega) h64999
  by_cases h65499 : i < 65499
  · exact pcRange166 i (by omega) h65499
  by_cases h65999 : i < 65999
  · exact pcRange167 i (by omega) h65999
  by_cases h66499 : i < 66499
  · exact pcRange168 i (by omega) h66499
  by_cases h66999 : i < 66999
  · exact pcRange169 i (by omega) h66999
  by_cases h67499 : i < 67499
  · exact pcRange170 i (by omega) h67499
  exact pcRange171 i (by omega) (by omega)

end Ant
