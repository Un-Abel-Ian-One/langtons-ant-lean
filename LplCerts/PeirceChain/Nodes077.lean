import LplCerts.PeirceChain.Data

/-! Node checks 211359–216358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange533 : ∀ i, 211359 ≤ i → i < 211859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 211359 500 = true)

theorem pchRange534 : ∀ i, 211859 ≤ i → i < 212359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 211859 500 = true)

theorem pchRange535 : ∀ i, 212359 ≤ i → i < 212859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 212359 500 = true)

theorem pchRange536 : ∀ i, 212859 ≤ i → i < 213359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 212859 500 = true)

theorem pchRange537 : ∀ i, 213359 ≤ i → i < 213859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 213359 500 = true)

theorem pchRange538 : ∀ i, 213859 ≤ i → i < 214359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 213859 500 = true)

theorem pchRange539 : ∀ i, 214359 ≤ i → i < 214859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 214359 500 = true)

theorem pchRange540 : ∀ i, 214859 ≤ i → i < 215359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 214859 500 = true)

theorem pchRange541 : ∀ i, 215359 ≤ i → i < 215859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 215359 500 = true)

theorem pchRange542 : ∀ i, 215859 ≤ i → i < 216359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 215859 500 = true)

theorem pchSpan77 : ∀ i, 211359 ≤ i → i < 216359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h211859 : i < 211859
  · exact pchRange533 i (by omega) h211859
  by_cases h212359 : i < 212359
  · exact pchRange534 i (by omega) h212359
  by_cases h212859 : i < 212859
  · exact pchRange535 i (by omega) h212859
  by_cases h213359 : i < 213359
  · exact pchRange536 i (by omega) h213359
  by_cases h213859 : i < 213859
  · exact pchRange537 i (by omega) h213859
  by_cases h214359 : i < 214359
  · exact pchRange538 i (by omega) h214359
  by_cases h214859 : i < 214859
  · exact pchRange539 i (by omega) h214859
  by_cases h215359 : i < 215359
  · exact pchRange540 i (by omega) h215359
  by_cases h215859 : i < 215859
  · exact pchRange541 i (by omega) h215859
  exact pchRange542 i (by omega) (by omega)

end Ant
