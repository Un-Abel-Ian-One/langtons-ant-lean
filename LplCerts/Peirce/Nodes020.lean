import LplCerts.Peirce.Data

/-! Node checks 38052–41375 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange111 : ∀ i, 38052 ≤ i → i < 38552 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 38052 500 = true)

theorem pcRange112 : ∀ i, 38552 ≤ i → i < 39052 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 38552 500 = true)

theorem pcRange113 : ∀ i, 39052 ≤ i → i < 39552 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 39052 500 = true)

theorem pcRange114 : ∀ i, 39552 ≤ i → i < 40050 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 39552 498 = true)

theorem pcRange115 : ∀ i, 40050 ≤ i → i < 40376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 40050 326 = true)

theorem pcRange116 : ∀ i, 40376 ≤ i → i < 40876 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 40376 500 = true)

theorem pcRange117 : ∀ i, 40876 ≤ i → i < 41376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 40876 500 = true)

theorem pcSpan20 : ∀ i, 38052 ≤ i → i < 41376 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h38552 : i < 38552
  · exact pcRange111 i (by omega) h38552
  by_cases h39052 : i < 39052
  · exact pcRange112 i (by omega) h39052
  by_cases h39552 : i < 39552
  · exact pcRange113 i (by omega) h39552
  by_cases h40050 : i < 40050
  · exact pcRange114 i (by omega) h40050
  by_cases h40376 : i < 40376
  · exact pcRange115 i (by omega) h40376
  by_cases h40876 : i < 40876
  · exact pcRange116 i (by omega) h40876
  exact pcRange117 i (by omega) (by omega)

end Ant
