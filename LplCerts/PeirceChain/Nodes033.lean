import LplCerts.PeirceChain.Data

/-! Node checks 42025–45025 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange173 : ∀ i, 42025 ≤ i → i < 42525 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 42025 500 = true)

theorem pchRange174 : ∀ i, 42525 ≤ i → i < 43025 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 42525 500 = true)

theorem pchRange175 : ∀ i, 43025 ≤ i → i < 43470 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 43025 445 = true)

theorem pchRange176 : ∀ i, 43470 ≤ i → i < 43526 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 43470 56 = true)

theorem pchRange177 : ∀ i, 43526 ≤ i → i < 44026 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 43526 500 = true)

theorem pchRange178 : ∀ i, 44026 ≤ i → i < 44526 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 44026 500 = true)

theorem pchRange179 : ∀ i, 44526 ≤ i → i < 45026 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 44526 500 = true)

theorem pchSpan33 : ∀ i, 42025 ≤ i → i < 45026 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h42525 : i < 42525
  · exact pchRange173 i (by omega) h42525
  by_cases h43025 : i < 43025
  · exact pchRange174 i (by omega) h43025
  by_cases h43470 : i < 43470
  · exact pchRange175 i (by omega) h43470
  by_cases h43526 : i < 43526
  · exact pchRange176 i (by omega) h43526
  by_cases h44026 : i < 44026
  · exact pchRange177 i (by omega) h44026
  by_cases h44526 : i < 44526
  · exact pchRange178 i (by omega) h44526
  exact pchRange179 i (by omega) (by omega)

end Ant
