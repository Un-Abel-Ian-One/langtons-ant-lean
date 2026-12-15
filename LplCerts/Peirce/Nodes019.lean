import LplCerts.Peirce.Data

/-! Node checks 34772–38051 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange104 : ∀ i, 34772 ≤ i → i < 35052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 34772 280 = true)

theorem pcRange105 : ∀ i, 35052 ≤ i → i < 35552 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 35052 500 = true)

theorem pcRange106 : ∀ i, 35552 ≤ i → i < 36052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 35552 500 = true)

theorem pcRange107 : ∀ i, 36052 ≤ i → i < 36552 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 36052 500 = true)

theorem pcRange108 : ∀ i, 36552 ≤ i → i < 37052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 36552 500 = true)

theorem pcRange109 : ∀ i, 37052 ≤ i → i < 37552 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 37052 500 = true)

theorem pcRange110 : ∀ i, 37552 ≤ i → i < 38052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 37552 500 = true)

theorem pcSpan19 : ∀ i, 34772 ≤ i → i < 38052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h35052 : i < 35052
  · exact pcRange104 i (by omega) h35052
  by_cases h35552 : i < 35552
  · exact pcRange105 i (by omega) h35552
  by_cases h36052 : i < 36052
  · exact pcRange106 i (by omega) h36052
  by_cases h36552 : i < 36552
  · exact pcRange107 i (by omega) h36552
  by_cases h37052 : i < 37052
  · exact pcRange108 i (by omega) h37052
  by_cases h37552 : i < 37552
  · exact pcRange109 i (by omega) h37552
  exact pcRange110 i (by omega) (by omega)

end Ant
