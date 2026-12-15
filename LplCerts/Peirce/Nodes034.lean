import LplCerts.Peirce.Data

/-! Node checks 93999–97998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange224 : ∀ i, 93999 ≤ i → i < 94499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 93999 500 = true)

theorem pcRange225 : ∀ i, 94499 ≤ i → i < 94999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 94499 500 = true)

theorem pcRange226 : ∀ i, 94999 ≤ i → i < 95499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 94999 500 = true)

theorem pcRange227 : ∀ i, 95499 ≤ i → i < 95999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 95499 500 = true)

theorem pcRange228 : ∀ i, 95999 ≤ i → i < 96499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 95999 500 = true)

theorem pcRange229 : ∀ i, 96499 ≤ i → i < 96999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 96499 500 = true)

theorem pcRange230 : ∀ i, 96999 ≤ i → i < 97499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 96999 500 = true)

theorem pcRange231 : ∀ i, 97499 ≤ i → i < 97999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 97499 500 = true)

theorem pcSpan34 : ∀ i, 93999 ≤ i → i < 97999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h94499 : i < 94499
  · exact pcRange224 i (by omega) h94499
  by_cases h94999 : i < 94999
  · exact pcRange225 i (by omega) h94999
  by_cases h95499 : i < 95499
  · exact pcRange226 i (by omega) h95499
  by_cases h95999 : i < 95999
  · exact pcRange227 i (by omega) h95999
  by_cases h96499 : i < 96499
  · exact pcRange228 i (by omega) h96499
  by_cases h96999 : i < 96999
  · exact pcRange229 i (by omega) h96999
  by_cases h97499 : i < 97499
  · exact pcRange230 i (by omega) h97499
  exact pcRange231 i (by omega) (by omega)

end Ant
