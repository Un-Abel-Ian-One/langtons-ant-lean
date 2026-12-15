import LplCerts.Peirce.Data

/-! Node checks 28267–31271 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange90 : ∀ i, 28267 ≤ i → i < 28767 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 28267 500 = true)

theorem pcRange91 : ∀ i, 28767 ≤ i → i < 29267 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 28767 500 = true)

theorem pcRange92 : ∀ i, 29267 ≤ i → i < 29609 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 29267 342 = true)

theorem pcRange93 : ∀ i, 29609 ≤ i → i < 29772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 29609 163 = true)

theorem pcRange94 : ∀ i, 29772 ≤ i → i < 30272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 29772 500 = true)

theorem pcRange95 : ∀ i, 30272 ≤ i → i < 30772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 30272 500 = true)

theorem pcRange96 : ∀ i, 30772 ≤ i → i < 31272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 30772 500 = true)

theorem pcSpan17 : ∀ i, 28267 ≤ i → i < 31272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h28767 : i < 28767
  · exact pcRange90 i (by omega) h28767
  by_cases h29267 : i < 29267
  · exact pcRange91 i (by omega) h29267
  by_cases h29609 : i < 29609
  · exact pcRange92 i (by omega) h29609
  by_cases h29772 : i < 29772
  · exact pcRange93 i (by omega) h29772
  by_cases h30272 : i < 30272
  · exact pcRange94 i (by omega) h30272
  by_cases h30772 : i < 30772
  · exact pcRange95 i (by omega) h30772
  exact pcRange96 i (by omega) (by omega)

end Ant
