import LplCerts.PeirceChain.Data

/-! Node checks 234359–239358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange579 : ∀ i, 234359 ≤ i → i < 234859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 234359 500 = true)

theorem pchRange580 : ∀ i, 234859 ≤ i → i < 235359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 234859 500 = true)

theorem pchRange581 : ∀ i, 235359 ≤ i → i < 235859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 235359 500 = true)

theorem pchRange582 : ∀ i, 235859 ≤ i → i < 236359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 235859 500 = true)

theorem pchRange583 : ∀ i, 236359 ≤ i → i < 236859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 236359 500 = true)

theorem pchRange584 : ∀ i, 236859 ≤ i → i < 237359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 236859 500 = true)

theorem pchRange585 : ∀ i, 237359 ≤ i → i < 237859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 237359 500 = true)

theorem pchRange586 : ∀ i, 237859 ≤ i → i < 238359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 237859 500 = true)

theorem pchRange587 : ∀ i, 238359 ≤ i → i < 238859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 238359 500 = true)

theorem pchRange588 : ∀ i, 238859 ≤ i → i < 239359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 238859 500 = true)

theorem pchSpan82 : ∀ i, 234359 ≤ i → i < 239359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h234859 : i < 234859
  · exact pchRange579 i (by omega) h234859
  by_cases h235359 : i < 235359
  · exact pchRange580 i (by omega) h235359
  by_cases h235859 : i < 235859
  · exact pchRange581 i (by omega) h235859
  by_cases h236359 : i < 236359
  · exact pchRange582 i (by omega) h236359
  by_cases h236859 : i < 236859
  · exact pchRange583 i (by omega) h236859
  by_cases h237359 : i < 237359
  · exact pchRange584 i (by omega) h237359
  by_cases h237859 : i < 237859
  · exact pchRange585 i (by omega) h237859
  by_cases h238359 : i < 238359
  · exact pchRange586 i (by omega) h238359
  by_cases h238859 : i < 238859
  · exact pchRange587 i (by omega) h238859
  exact pchRange588 i (by omega) (by omega)

end Ant
