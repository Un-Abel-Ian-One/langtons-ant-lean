import LplCerts.Peirce.Data

/-! Node checks 110499–114498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange257 : ∀ i, 110499 ≤ i → i < 110999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 110499 500 = true)

theorem pcRange258 : ∀ i, 110999 ≤ i → i < 111499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 110999 500 = true)

theorem pcRange259 : ∀ i, 111499 ≤ i → i < 111999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 111499 500 = true)

theorem pcRange260 : ∀ i, 111999 ≤ i → i < 112499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 111999 500 = true)

theorem pcRange261 : ∀ i, 112499 ≤ i → i < 112999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 112499 500 = true)

theorem pcRange262 : ∀ i, 112999 ≤ i → i < 113499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 112999 500 = true)

theorem pcRange263 : ∀ i, 113499 ≤ i → i < 113999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 113499 500 = true)

theorem pcRange264 : ∀ i, 113999 ≤ i → i < 114499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 113999 500 = true)

theorem pcSpan38 : ∀ i, 110499 ≤ i → i < 114499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h110999 : i < 110999
  · exact pcRange257 i (by omega) h110999
  by_cases h111499 : i < 111499
  · exact pcRange258 i (by omega) h111499
  by_cases h111999 : i < 111999
  · exact pcRange259 i (by omega) h111999
  by_cases h112499 : i < 112499
  · exact pcRange260 i (by omega) h112499
  by_cases h112999 : i < 112999
  · exact pcRange261 i (by omega) h112999
  by_cases h113499 : i < 113499
  · exact pcRange262 i (by omega) h113499
  by_cases h113999 : i < 113999
  · exact pcRange263 i (by omega) h113999
  exact pcRange264 i (by omega) (by omega)

end Ant
