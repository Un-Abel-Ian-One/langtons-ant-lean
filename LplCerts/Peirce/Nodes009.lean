import LplCerts.Peirce.Data

/-! Node checks 9475–11519 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange45 : ∀ i, 9475 ≤ i → i < 9889 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 9475 414 = true)

theorem pcRange46 : ∀ i, 9889 ≤ i → i < 10183 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 9889 294 = true)

theorem pcRange47 : ∀ i, 10183 ≤ i → i < 10683 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 10183 500 = true)

theorem pcRange48 : ∀ i, 10683 ≤ i → i < 11161 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 10683 478 = true)

theorem pcRange49 : ∀ i, 11161 ≤ i → i < 11520 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 11161 359 = true)

theorem pcSpan9 : ∀ i, 9475 ≤ i → i < 11520 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h9889 : i < 9889
  · exact pcRange45 i (by omega) h9889
  by_cases h10183 : i < 10183
  · exact pcRange46 i (by omega) h10183
  by_cases h10683 : i < 10683
  · exact pcRange47 i (by omega) h10683
  by_cases h11161 : i < 11161
  · exact pcRange48 i (by omega) h11161
  exact pcRange49 i (by omega) (by omega)

end Ant
