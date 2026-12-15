import LplCerts.Peirce.Data

/-! Node checks 24768–28266 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange83 : ∀ i, 24768 ≤ i → i < 25268 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 24768 500 = true)

theorem pcRange84 : ∀ i, 25268 ≤ i → i < 25768 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 25268 500 = true)

theorem pcRange85 : ∀ i, 25768 ≤ i → i < 26268 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 25768 500 = true)

theorem pcRange86 : ∀ i, 26268 ≤ i → i < 26767 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 26268 499 = true)

theorem pcRange87 : ∀ i, 26767 ≤ i → i < 27267 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 26767 500 = true)

theorem pcRange88 : ∀ i, 27267 ≤ i → i < 27767 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 27267 500 = true)

theorem pcRange89 : ∀ i, 27767 ≤ i → i < 28267 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 27767 500 = true)

theorem pcSpan16 : ∀ i, 24768 ≤ i → i < 28267 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h25268 : i < 25268
  · exact pcRange83 i (by omega) h25268
  by_cases h25768 : i < 25768
  · exact pcRange84 i (by omega) h25768
  by_cases h26268 : i < 26268
  · exact pcRange85 i (by omega) h26268
  by_cases h26767 : i < 26767
  · exact pcRange86 i (by omega) h26767
  by_cases h27267 : i < 27267
  · exact pcRange87 i (by omega) h27267
  by_cases h27767 : i < 27767
  · exact pcRange88 i (by omega) h27767
  exact pcRange89 i (by omega) (by omega)

end Ant
