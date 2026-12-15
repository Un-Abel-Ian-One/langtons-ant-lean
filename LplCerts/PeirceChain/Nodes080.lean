import LplCerts.PeirceChain.Data

/-! Node checks 225359–230358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange561 : ∀ i, 225359 ≤ i → i < 225859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 225359 500 = true)

theorem pchRange562 : ∀ i, 225859 ≤ i → i < 226359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 225859 500 = true)

theorem pchRange563 : ∀ i, 226359 ≤ i → i < 226859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 226359 500 = true)

theorem pchRange564 : ∀ i, 226859 ≤ i → i < 227359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 226859 500 = true)

theorem pchRange565 : ∀ i, 227359 ≤ i → i < 227859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 227359 500 = true)

theorem pchRange566 : ∀ i, 227859 ≤ i → i < 228359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 227859 500 = true)

theorem pchRange567 : ∀ i, 228359 ≤ i → i < 228859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 228359 500 = true)

theorem pchRange568 : ∀ i, 228859 ≤ i → i < 229359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 228859 500 = true)

theorem pchRange569 : ∀ i, 229359 ≤ i → i < 229859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 229359 500 = true)

theorem pchRange570 : ∀ i, 229859 ≤ i → i < 230359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 229859 500 = true)

theorem pchSpan80 : ∀ i, 225359 ≤ i → i < 230359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h225859 : i < 225859
  · exact pchRange561 i (by omega) h225859
  by_cases h226359 : i < 226359
  · exact pchRange562 i (by omega) h226359
  by_cases h226859 : i < 226859
  · exact pchRange563 i (by omega) h226859
  by_cases h227359 : i < 227359
  · exact pchRange564 i (by omega) h227359
  by_cases h227859 : i < 227859
  · exact pchRange565 i (by omega) h227859
  by_cases h228359 : i < 228359
  · exact pchRange566 i (by omega) h228359
  by_cases h228859 : i < 228859
  · exact pchRange567 i (by omega) h228859
  by_cases h229359 : i < 229359
  · exact pchRange568 i (by omega) h229359
  by_cases h229859 : i < 229859
  · exact pchRange569 i (by omega) h229859
  exact pchRange570 i (by omega) (by omega)

end Ant
