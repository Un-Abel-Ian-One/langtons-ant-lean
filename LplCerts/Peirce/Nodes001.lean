import LplCerts.Peirce.Data

/-! Node checks 256–732 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange5 : ∀ i, 256 ≤ i → i < 337 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 256 81 = true)

theorem pcRange6 : ∀ i, 337 ≤ i → i < 402 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 337 65 = true)

theorem pcRange7 : ∀ i, 402 ≤ i → i < 525 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 402 123 = true)

theorem pcRange8 : ∀ i, 525 ≤ i → i < 573 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 525 48 = true)

theorem pcRange9 : ∀ i, 573 ≤ i → i < 733 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 573 160 = true)

theorem pcSpan1 : ∀ i, 256 ≤ i → i < 733 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h337 : i < 337
  · exact pcRange5 i (by omega) h337
  by_cases h402 : i < 402
  · exact pcRange6 i (by omega) h402
  by_cases h525 : i < 525
  · exact pcRange7 i (by omega) h525
  by_cases h573 : i < 573
  · exact pcRange8 i (by omega) h573
  exact pcRange9 i (by omega) (by omega)

end Ant
