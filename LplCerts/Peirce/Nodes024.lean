import LplCerts.Peirce.Data

/-! Node checks 52560–56002 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange141 : ∀ i, 52560 ≤ i → i < 53003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 52560 443 = true)

theorem pcRange142 : ∀ i, 53003 ≤ i → i < 53503 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 53003 500 = true)

theorem pcRange143 : ∀ i, 53503 ≤ i → i < 54003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 53503 500 = true)

theorem pcRange144 : ∀ i, 54003 ≤ i → i < 54503 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 54003 500 = true)

theorem pcRange145 : ∀ i, 54503 ≤ i → i < 55003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 54503 500 = true)

theorem pcRange146 : ∀ i, 55003 ≤ i → i < 55503 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 55003 500 = true)

theorem pcRange147 : ∀ i, 55503 ≤ i → i < 56003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 55503 500 = true)

theorem pcSpan24 : ∀ i, 52560 ≤ i → i < 56003 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h53003 : i < 53003
  · exact pcRange141 i (by omega) h53003
  by_cases h53503 : i < 53503
  · exact pcRange142 i (by omega) h53503
  by_cases h54003 : i < 54003
  · exact pcRange143 i (by omega) h54003
  by_cases h54503 : i < 54503
  · exact pcRange144 i (by omega) h54503
  by_cases h55003 : i < 55003
  · exact pcRange145 i (by omega) h55003
  by_cases h55503 : i < 55503
  · exact pcRange146 i (by omega) h55503
  exact pcRange147 i (by omega) (by omega)

end Ant
