import LplCerts.Peirce.Data

/-! Node checks 44876–48769 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange125 : ∀ i, 44876 ≤ i → i < 45376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 44876 500 = true)

theorem pcRange126 : ∀ i, 45376 ≤ i → i < 45770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 45376 394 = true)

theorem pcRange127 : ∀ i, 45770 ≤ i → i < 46270 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 45770 500 = true)

theorem pcRange128 : ∀ i, 46270 ≤ i → i < 46770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 46270 500 = true)

theorem pcRange129 : ∀ i, 46770 ≤ i → i < 47270 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 46770 500 = true)

theorem pcRange130 : ∀ i, 47270 ≤ i → i < 47770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 47270 500 = true)

theorem pcRange131 : ∀ i, 47770 ≤ i → i < 48270 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 47770 500 = true)

theorem pcRange132 : ∀ i, 48270 ≤ i → i < 48770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 48270 500 = true)

theorem pcSpan22 : ∀ i, 44876 ≤ i → i < 48770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h45376 : i < 45376
  · exact pcRange125 i (by omega) h45376
  by_cases h45770 : i < 45770
  · exact pcRange126 i (by omega) h45770
  by_cases h46270 : i < 46270
  · exact pcRange127 i (by omega) h46270
  by_cases h46770 : i < 46770
  · exact pcRange128 i (by omega) h46770
  by_cases h47270 : i < 47270
  · exact pcRange129 i (by omega) h47270
  by_cases h47770 : i < 47770
  · exact pcRange130 i (by omega) h47770
  by_cases h48270 : i < 48270
  · exact pcRange131 i (by omega) h48270
  exact pcRange132 i (by omega) (by omega)

end Ant
