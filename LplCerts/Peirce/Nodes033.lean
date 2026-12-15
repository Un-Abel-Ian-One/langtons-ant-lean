import LplCerts.Peirce.Data

/-! Node checks 89499–93998 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange215 : ∀ i, 89499 ≤ i → i < 89999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 89499 500 = true)

theorem pcRange216 : ∀ i, 89999 ≤ i → i < 90499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 89999 500 = true)

theorem pcRange217 : ∀ i, 90499 ≤ i → i < 90999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 90499 500 = true)

theorem pcRange218 : ∀ i, 90999 ≤ i → i < 91499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 90999 500 = true)

theorem pcRange219 : ∀ i, 91499 ≤ i → i < 91999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 91499 500 = true)

theorem pcRange220 : ∀ i, 91999 ≤ i → i < 92499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 91999 500 = true)

theorem pcRange221 : ∀ i, 92499 ≤ i → i < 92999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 92499 500 = true)

theorem pcRange222 : ∀ i, 92999 ≤ i → i < 93499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 92999 500 = true)

theorem pcRange223 : ∀ i, 93499 ≤ i → i < 93999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 93499 500 = true)

theorem pcSpan33 : ∀ i, 89499 ≤ i → i < 93999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h89999 : i < 89999
  · exact pcRange215 i (by omega) h89999
  by_cases h90499 : i < 90499
  · exact pcRange216 i (by omega) h90499
  by_cases h90999 : i < 90999
  · exact pcRange217 i (by omega) h90999
  by_cases h91499 : i < 91499
  · exact pcRange218 i (by omega) h91499
  by_cases h91999 : i < 91999
  · exact pcRange219 i (by omega) h91999
  by_cases h92499 : i < 92499
  · exact pcRange220 i (by omega) h92499
  by_cases h92999 : i < 92999
  · exact pcRange221 i (by omega) h92999
  by_cases h93499 : i < 93499
  · exact pcRange222 i (by omega) h93499
  exact pcRange223 i (by omega) (by omega)

end Ant
