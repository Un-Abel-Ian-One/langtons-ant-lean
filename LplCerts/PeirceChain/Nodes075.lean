import LplCerts.PeirceChain.Data

/-! Node checks 201859–207358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange514 : ∀ i, 201859 ≤ i → i < 202359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 201859 500 = true)

theorem pchRange515 : ∀ i, 202359 ≤ i → i < 202859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 202359 500 = true)

theorem pchRange516 : ∀ i, 202859 ≤ i → i < 203359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 202859 500 = true)

theorem pchRange517 : ∀ i, 203359 ≤ i → i < 203859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 203359 500 = true)

theorem pchRange518 : ∀ i, 203859 ≤ i → i < 204359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 203859 500 = true)

theorem pchRange519 : ∀ i, 204359 ≤ i → i < 204859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 204359 500 = true)

theorem pchRange520 : ∀ i, 204859 ≤ i → i < 205359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 204859 500 = true)

theorem pchRange521 : ∀ i, 205359 ≤ i → i < 205859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 205359 500 = true)

theorem pchRange522 : ∀ i, 205859 ≤ i → i < 206359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 205859 500 = true)

theorem pchRange523 : ∀ i, 206359 ≤ i → i < 206859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 206359 500 = true)

theorem pchRange524 : ∀ i, 206859 ≤ i → i < 207359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 206859 500 = true)

theorem pchSpan75 : ∀ i, 201859 ≤ i → i < 207359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h202359 : i < 202359
  · exact pchRange514 i (by omega) h202359
  by_cases h202859 : i < 202859
  · exact pchRange515 i (by omega) h202859
  by_cases h203359 : i < 203359
  · exact pchRange516 i (by omega) h203359
  by_cases h203859 : i < 203859
  · exact pchRange517 i (by omega) h203859
  by_cases h204359 : i < 204359
  · exact pchRange518 i (by omega) h204359
  by_cases h204859 : i < 204859
  · exact pchRange519 i (by omega) h204859
  by_cases h205359 : i < 205359
  · exact pchRange520 i (by omega) h205359
  by_cases h205859 : i < 205859
  · exact pchRange521 i (by omega) h205859
  by_cases h206359 : i < 206359
  · exact pchRange522 i (by omega) h206359
  by_cases h206859 : i < 206859
  · exact pchRange523 i (by omega) h206859
  exact pchRange524 i (by omega) (by omega)

end Ant
