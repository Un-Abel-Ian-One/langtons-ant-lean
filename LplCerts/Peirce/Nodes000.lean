import LplCerts.Peirce.Data

/-! Node checks 0–255 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange0 : ∀ i, 0 ≤ i → i < 37 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 0 37 = true)

theorem pcRange1 : ∀ i, 37 ≤ i → i < 101 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 37 64 = true)

theorem pcRange2 : ∀ i, 101 ≤ i → i < 141 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 101 40 = true)

theorem pcRange3 : ∀ i, 141 ≤ i → i < 204 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 141 63 = true)

theorem pcRange4 : ∀ i, 204 ≤ i → i < 256 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 204 52 = true)

theorem pcSpan0 : ∀ i, 0 ≤ i → i < 256 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h37 : i < 37
  · exact pcRange0 i (by omega) h37
  by_cases h101 : i < 101
  · exact pcRange1 i (by omega) h101
  by_cases h141 : i < 141
  · exact pcRange2 i (by omega) h141
  by_cases h204 : i < 204
  · exact pcRange3 i (by omega) h204
  exact pcRange4 i (by omega) (by omega)

end Ant
