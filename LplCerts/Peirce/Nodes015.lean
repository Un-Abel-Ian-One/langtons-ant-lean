import LplCerts.Peirce.Data

/-! Node checks 22458–24767 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange77 : ∀ i, 22458 ≤ i → i < 22958 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 22458 500 = true)

theorem pcRange78 : ∀ i, 22958 ≤ i → i < 23458 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 22958 500 = true)

theorem pcRange79 : ∀ i, 23458 ≤ i → i < 23958 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 23458 500 = true)

theorem pcRange80 : ∀ i, 23958 ≤ i → i < 24458 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 23958 500 = true)

theorem pcRange81 : ∀ i, 24458 ≤ i → i < 24685 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 24458 227 = true)

theorem pcRange82 : ∀ i, 24685 ≤ i → i < 24768 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 24685 83 = true)

theorem pcSpan15 : ∀ i, 22458 ≤ i → i < 24768 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h22958 : i < 22958
  · exact pcRange77 i (by omega) h22958
  by_cases h23458 : i < 23458
  · exact pcRange78 i (by omega) h23458
  by_cases h23958 : i < 23958
  · exact pcRange79 i (by omega) h23958
  by_cases h24458 : i < 24458
  · exact pcRange80 i (by omega) h24458
  by_cases h24685 : i < 24685
  · exact pcRange81 i (by omega) h24685
  exact pcRange82 i (by omega) (by omega)

end Ant
