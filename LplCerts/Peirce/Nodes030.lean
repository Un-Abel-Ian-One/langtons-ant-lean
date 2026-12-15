import LplCerts.Peirce.Data

/-! Node checks 76999–81498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange190 : ∀ i, 76999 ≤ i → i < 77499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 76999 500 = true)

theorem pcRange191 : ∀ i, 77499 ≤ i → i < 77999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 77499 500 = true)

theorem pcRange192 : ∀ i, 77999 ≤ i → i < 78499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 77999 500 = true)

theorem pcRange193 : ∀ i, 78499 ≤ i → i < 78999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 78499 500 = true)

theorem pcRange194 : ∀ i, 78999 ≤ i → i < 79499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 78999 500 = true)

theorem pcRange195 : ∀ i, 79499 ≤ i → i < 79999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 79499 500 = true)

theorem pcRange196 : ∀ i, 79999 ≤ i → i < 80499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 79999 500 = true)

theorem pcRange197 : ∀ i, 80499 ≤ i → i < 80999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 80499 500 = true)

theorem pcRange198 : ∀ i, 80999 ≤ i → i < 81499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 80999 500 = true)

theorem pcSpan30 : ∀ i, 76999 ≤ i → i < 81499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h77499 : i < 77499
  · exact pcRange190 i (by omega) h77499
  by_cases h77999 : i < 77999
  · exact pcRange191 i (by omega) h77999
  by_cases h78499 : i < 78499
  · exact pcRange192 i (by omega) h78499
  by_cases h78999 : i < 78999
  · exact pcRange193 i (by omega) h78999
  by_cases h79499 : i < 79499
  · exact pcRange194 i (by omega) h79499
  by_cases h79999 : i < 79999
  · exact pcRange195 i (by omega) h79999
  by_cases h80499 : i < 80499
  · exact pcRange196 i (by omega) h80499
  by_cases h80999 : i < 80999
  · exact pcRange197 i (by omega) h80999
  exact pcRange198 i (by omega) (by omega)

end Ant
