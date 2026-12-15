import LplCerts.Peirce.Data

/-! Node checks 733–1311 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange10 : ∀ i, 733 ≤ i → i < 841 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 733 108 = true)

theorem pcRange11 : ∀ i, 841 ≤ i → i < 899 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 841 58 = true)

theorem pcRange12 : ∀ i, 899 ≤ i → i < 980 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 899 81 = true)

theorem pcRange13 : ∀ i, 980 ≤ i → i < 1211 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 980 231 = true)

theorem pcRange14 : ∀ i, 1211 ≤ i → i < 1312 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1211 101 = true)

theorem pcSpan2 : ∀ i, 733 ≤ i → i < 1312 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h841 : i < 841
  · exact pcRange10 i (by omega) h841
  by_cases h899 : i < 899
  · exact pcRange11 i (by omega) h899
  by_cases h980 : i < 980
  · exact pcRange12 i (by omega) h980
  by_cases h1211 : i < 1211
  · exact pcRange13 i (by omega) h1211
  exact pcRange14 i (by omega) (by omega)

end Ant
