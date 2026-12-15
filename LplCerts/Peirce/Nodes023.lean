import LplCerts.Peirce.Data

/-! Node checks 48770–52559 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange133 : ∀ i, 48770 ≤ i → i < 49270 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 48770 500 = true)

theorem pcRange134 : ∀ i, 49270 ≤ i → i < 49770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 49270 500 = true)

theorem pcRange135 : ∀ i, 49770 ≤ i → i < 50270 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 49770 500 = true)

theorem pcRange136 : ∀ i, 50270 ≤ i → i < 50770 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 50270 500 = true)

theorem pcRange137 : ∀ i, 50770 ≤ i → i < 51060 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 50770 290 = true)

theorem pcRange138 : ∀ i, 51060 ≤ i → i < 51560 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 51060 500 = true)

theorem pcRange139 : ∀ i, 51560 ≤ i → i < 52060 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 51560 500 = true)

theorem pcRange140 : ∀ i, 52060 ≤ i → i < 52560 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 52060 500 = true)

theorem pcSpan23 : ∀ i, 48770 ≤ i → i < 52560 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h49270 : i < 49270
  · exact pcRange133 i (by omega) h49270
  by_cases h49770 : i < 49770
  · exact pcRange134 i (by omega) h49770
  by_cases h50270 : i < 50270
  · exact pcRange135 i (by omega) h50270
  by_cases h50770 : i < 50770
  · exact pcRange136 i (by omega) h50770
  by_cases h51060 : i < 51060
  · exact pcRange137 i (by omega) h51060
  by_cases h51560 : i < 51560
  · exact pcRange138 i (by omega) h51560
  by_cases h52060 : i < 52060
  · exact pcRange139 i (by omega) h52060
  exact pcRange140 i (by omega) (by omega)

end Ant
