import LplCerts.Peirce.Data

/-! Node checks 1312–2135 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange15 : ∀ i, 1312 ≤ i → i < 1405 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1312 93 = true)

theorem pcRange16 : ∀ i, 1405 ≤ i → i < 1696 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1405 291 = true)

theorem pcRange17 : ∀ i, 1696 ≤ i → i < 1813 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1696 117 = true)

theorem pcRange18 : ∀ i, 1813 ≤ i → i < 1977 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1813 164 = true)

theorem pcRange19 : ∀ i, 1977 ≤ i → i < 2136 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 1977 159 = true)

theorem pcSpan3 : ∀ i, 1312 ≤ i → i < 2136 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h1405 : i < 1405
  · exact pcRange15 i (by omega) h1405
  by_cases h1696 : i < 1696
  · exact pcRange16 i (by omega) h1696
  by_cases h1813 : i < 1813
  · exact pcRange17 i (by omega) h1813
  by_cases h1977 : i < 1977
  · exact pcRange18 i (by omega) h1977
  exact pcRange19 i (by omega) (by omega)

end Ant
