import LplCerts.Peirce.Data

/-! Node checks 67999–72498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange172 : ∀ i, 67999 ≤ i → i < 68499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 67999 500 = true)

theorem pcRange173 : ∀ i, 68499 ≤ i → i < 68999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 68499 500 = true)

theorem pcRange174 : ∀ i, 68999 ≤ i → i < 69499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 68999 500 = true)

theorem pcRange175 : ∀ i, 69499 ≤ i → i < 69999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 69499 500 = true)

theorem pcRange176 : ∀ i, 69999 ≤ i → i < 70499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 69999 500 = true)

theorem pcRange177 : ∀ i, 70499 ≤ i → i < 70999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 70499 500 = true)

theorem pcRange178 : ∀ i, 70999 ≤ i → i < 71499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 70999 500 = true)

theorem pcRange179 : ∀ i, 71499 ≤ i → i < 71999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 71499 500 = true)

theorem pcRange180 : ∀ i, 71999 ≤ i → i < 72499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 71999 500 = true)

theorem pcSpan28 : ∀ i, 67999 ≤ i → i < 72499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h68499 : i < 68499
  · exact pcRange172 i (by omega) h68499
  by_cases h68999 : i < 68999
  · exact pcRange173 i (by omega) h68999
  by_cases h69499 : i < 69499
  · exact pcRange174 i (by omega) h69499
  by_cases h69999 : i < 69999
  · exact pcRange175 i (by omega) h69999
  by_cases h70499 : i < 70499
  · exact pcRange176 i (by omega) h70499
  by_cases h70999 : i < 70999
  · exact pcRange177 i (by omega) h70999
  by_cases h71499 : i < 71499
  · exact pcRange178 i (by omega) h71499
  by_cases h71999 : i < 71999
  · exact pcRange179 i (by omega) h71999
  exact pcRange180 i (by omega) (by omega)

end Ant
