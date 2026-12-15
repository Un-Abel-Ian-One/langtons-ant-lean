import LplCerts.Peirce.Data

/-! Node checks 106499–110498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange249 : ∀ i, 106499 ≤ i → i < 106999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 106499 500 = true)

theorem pcRange250 : ∀ i, 106999 ≤ i → i < 107499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 106999 500 = true)

theorem pcRange251 : ∀ i, 107499 ≤ i → i < 107999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 107499 500 = true)

theorem pcRange252 : ∀ i, 107999 ≤ i → i < 108499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 107999 500 = true)

theorem pcRange253 : ∀ i, 108499 ≤ i → i < 108999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 108499 500 = true)

theorem pcRange254 : ∀ i, 108999 ≤ i → i < 109499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 108999 500 = true)

theorem pcRange255 : ∀ i, 109499 ≤ i → i < 109999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 109499 500 = true)

theorem pcRange256 : ∀ i, 109999 ≤ i → i < 110499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 109999 500 = true)

theorem pcSpan37 : ∀ i, 106499 ≤ i → i < 110499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h106999 : i < 106999
  · exact pcRange249 i (by omega) h106999
  by_cases h107499 : i < 107499
  · exact pcRange250 i (by omega) h107499
  by_cases h107999 : i < 107999
  · exact pcRange251 i (by omega) h107999
  by_cases h108499 : i < 108499
  · exact pcRange252 i (by omega) h108499
  by_cases h108999 : i < 108999
  · exact pcRange253 i (by omega) h108999
  by_cases h109499 : i < 109499
  · exact pcRange254 i (by omega) h109499
  by_cases h109999 : i < 109999
  · exact pcRange255 i (by omega) h109999
  exact pcRange256 i (by omega) (by omega)

end Ant
