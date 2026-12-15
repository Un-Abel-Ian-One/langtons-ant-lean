import LplCerts.Peirce.Data

/-! Node checks 59999–63998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange156 : ∀ i, 59999 ≤ i → i < 60499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 59999 500 = true)

theorem pcRange157 : ∀ i, 60499 ≤ i → i < 60999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 60499 500 = true)

theorem pcRange158 : ∀ i, 60999 ≤ i → i < 61499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 60999 500 = true)

theorem pcRange159 : ∀ i, 61499 ≤ i → i < 61999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 61499 500 = true)

theorem pcRange160 : ∀ i, 61999 ≤ i → i < 62499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 61999 500 = true)

theorem pcRange161 : ∀ i, 62499 ≤ i → i < 62999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 62499 500 = true)

theorem pcRange162 : ∀ i, 62999 ≤ i → i < 63499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 62999 500 = true)

theorem pcRange163 : ∀ i, 63499 ≤ i → i < 63999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 63499 500 = true)

theorem pcSpan26 : ∀ i, 59999 ≤ i → i < 63999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h60499 : i < 60499
  · exact pcRange156 i (by omega) h60499
  by_cases h60999 : i < 60999
  · exact pcRange157 i (by omega) h60999
  by_cases h61499 : i < 61499
  · exact pcRange158 i (by omega) h61499
  by_cases h61999 : i < 61999
  · exact pcRange159 i (by omega) h61999
  by_cases h62499 : i < 62499
  · exact pcRange160 i (by omega) h62499
  by_cases h62999 : i < 62999
  · exact pcRange161 i (by omega) h62999
  by_cases h63499 : i < 63499
  · exact pcRange162 i (by omega) h63499
  exact pcRange163 i (by omega) (by omega)

end Ant
