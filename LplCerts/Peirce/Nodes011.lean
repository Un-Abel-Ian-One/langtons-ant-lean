import LplCerts.Peirce.Data

/-! Node checks 13470–15653 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange56 : ∀ i, 13470 ≤ i → i < 13970 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 13470 500 = true)

theorem pcRange57 : ∀ i, 13970 ≤ i → i < 14470 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 13970 500 = true)

theorem pcRange58 : ∀ i, 14470 ≤ i → i < 14970 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 14470 500 = true)

theorem pcRange59 : ∀ i, 14970 ≤ i → i < 15341 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 14970 371 = true)

theorem pcRange60 : ∀ i, 15341 ≤ i → i < 15654 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 15341 313 = true)

theorem pcSpan11 : ∀ i, 13470 ≤ i → i < 15654 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h13970 : i < 13970
  · exact pcRange56 i (by omega) h13970
  by_cases h14470 : i < 14470
  · exact pcRange57 i (by omega) h14470
  by_cases h14970 : i < 14970
  · exact pcRange58 i (by omega) h14970
  by_cases h15341 : i < 15341
  · exact pcRange59 i (by omega) h15341
  exact pcRange60 i (by omega) (by omega)

end Ant
