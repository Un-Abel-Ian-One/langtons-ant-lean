import LplCerts.Peirce.Data

/-! Node checks 41376–44875 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange118 : ∀ i, 41376 ≤ i → i < 41876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 41376 500 = true)

theorem pcRange119 : ∀ i, 41876 ≤ i → i < 42376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 41876 500 = true)

theorem pcRange120 : ∀ i, 42376 ≤ i → i < 42876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 42376 500 = true)

theorem pcRange121 : ∀ i, 42876 ≤ i → i < 43376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 42876 500 = true)

theorem pcRange122 : ∀ i, 43376 ≤ i → i < 43876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 43376 500 = true)

theorem pcRange123 : ∀ i, 43876 ≤ i → i < 44376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 43876 500 = true)

theorem pcRange124 : ∀ i, 44376 ≤ i → i < 44876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 44376 500 = true)

theorem pcSpan21 : ∀ i, 41376 ≤ i → i < 44876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h41876 : i < 41876
  · exact pcRange118 i (by omega) h41876
  by_cases h42376 : i < 42376
  · exact pcRange119 i (by omega) h42376
  by_cases h42876 : i < 42876
  · exact pcRange120 i (by omega) h42876
  by_cases h43376 : i < 43376
  · exact pcRange121 i (by omega) h43376
  by_cases h43876 : i < 43876
  · exact pcRange122 i (by omega) h43876
  by_cases h44376 : i < 44376
  · exact pcRange123 i (by omega) h44376
  exact pcRange124 i (by omega) (by omega)

end Ant
