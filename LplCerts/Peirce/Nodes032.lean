import LplCerts.Peirce.Data

/-! Node checks 85499–89498 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange207 : ∀ i, 85499 ≤ i → i < 85999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 85499 500 = true)

theorem pcRange208 : ∀ i, 85999 ≤ i → i < 86499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 85999 500 = true)

theorem pcRange209 : ∀ i, 86499 ≤ i → i < 86999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 86499 500 = true)

theorem pcRange210 : ∀ i, 86999 ≤ i → i < 87499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 86999 500 = true)

theorem pcRange211 : ∀ i, 87499 ≤ i → i < 87999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 87499 500 = true)

theorem pcRange212 : ∀ i, 87999 ≤ i → i < 88499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 87999 500 = true)

theorem pcRange213 : ∀ i, 88499 ≤ i → i < 88999 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 88499 500 = true)

theorem pcRange214 : ∀ i, 88999 ≤ i → i < 89499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 88999 500 = true)

theorem pcSpan32 : ∀ i, 85499 ≤ i → i < 89499 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h85999 : i < 85999
  · exact pcRange207 i (by omega) h85999
  by_cases h86499 : i < 86499
  · exact pcRange208 i (by omega) h86499
  by_cases h86999 : i < 86999
  · exact pcRange209 i (by omega) h86999
  by_cases h87499 : i < 87499
  · exact pcRange210 i (by omega) h87499
  by_cases h87999 : i < 87999
  · exact pcRange211 i (by omega) h87999
  by_cases h88499 : i < 88499
  · exact pcRange212 i (by omega) h88499
  by_cases h88999 : i < 88999
  · exact pcRange213 i (by omega) h88999
  exact pcRange214 i (by omega) (by omega)

end Ant
