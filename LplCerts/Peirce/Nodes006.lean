import LplCerts.Peirce.Data

/-! Node checks 4617–5963 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange30 : ∀ i, 4617 ≤ i → i < 5026 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 4617 409 = true)

theorem pcRange31 : ∀ i, 5026 ≤ i → i < 5418 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 5026 392 = true)

theorem pcRange32 : ∀ i, 5418 ≤ i → i < 5665 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 5418 247 = true)

theorem pcRange33 : ∀ i, 5665 ≤ i → i < 5705 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 5665 40 = true)

theorem pcRange34 : ∀ i, 5705 ≤ i → i < 5964 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 5705 259 = true)

theorem pcSpan6 : ∀ i, 4617 ≤ i → i < 5964 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h5026 : i < 5026
  · exact pcRange30 i (by omega) h5026
  by_cases h5418 : i < 5418
  · exact pcRange31 i (by omega) h5418
  by_cases h5665 : i < 5665
  · exact pcRange32 i (by omega) h5665
  by_cases h5705 : i < 5705
  · exact pcRange33 i (by omega) h5705
  exact pcRange34 i (by omega) (by omega)

end Ant
