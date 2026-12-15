import LplCerts.Peirce.Data

/-! Node checks 81499–85498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange199 : ∀ i, 81499 ≤ i → i < 81999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 81499 500 = true)

theorem pcRange200 : ∀ i, 81999 ≤ i → i < 82499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 81999 500 = true)

theorem pcRange201 : ∀ i, 82499 ≤ i → i < 82999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 82499 500 = true)

theorem pcRange202 : ∀ i, 82999 ≤ i → i < 83499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 82999 500 = true)

theorem pcRange203 : ∀ i, 83499 ≤ i → i < 83999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 83499 500 = true)

theorem pcRange204 : ∀ i, 83999 ≤ i → i < 84499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 83999 500 = true)

theorem pcRange205 : ∀ i, 84499 ≤ i → i < 84999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 84499 500 = true)

theorem pcRange206 : ∀ i, 84999 ≤ i → i < 85499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 84999 500 = true)

theorem pcSpan31 : ∀ i, 81499 ≤ i → i < 85499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h81999 : i < 81999
  · exact pcRange199 i (by omega) h81999
  by_cases h82499 : i < 82499
  · exact pcRange200 i (by omega) h82499
  by_cases h82999 : i < 82999
  · exact pcRange201 i (by omega) h82999
  by_cases h83499 : i < 83499
  · exact pcRange202 i (by omega) h83499
  by_cases h83999 : i < 83999
  · exact pcRange203 i (by omega) h83999
  by_cases h84499 : i < 84499
  · exact pcRange204 i (by omega) h84499
  by_cases h84999 : i < 84999
  · exact pcRange205 i (by omega) h84999
  exact pcRange206 i (by omega) (by omega)

end Ant
