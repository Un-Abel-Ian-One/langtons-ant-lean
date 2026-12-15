import LplCerts.PeirceChain.Data

/-! Node checks 239359–243858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange589 : ∀ i, 239359 ≤ i → i < 239859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 239359 500 = true)

theorem pchRange590 : ∀ i, 239859 ≤ i → i < 240359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 239859 500 = true)

theorem pchRange591 : ∀ i, 240359 ≤ i → i < 240859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 240359 500 = true)

theorem pchRange592 : ∀ i, 240859 ≤ i → i < 241359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 240859 500 = true)

theorem pchRange593 : ∀ i, 241359 ≤ i → i < 241859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 241359 500 = true)

theorem pchRange594 : ∀ i, 241859 ≤ i → i < 242359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 241859 500 = true)

theorem pchRange595 : ∀ i, 242359 ≤ i → i < 242859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 242359 500 = true)

theorem pchRange596 : ∀ i, 242859 ≤ i → i < 243359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 242859 500 = true)

theorem pchRange597 : ∀ i, 243359 ≤ i → i < 243859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 243359 500 = true)

theorem pchSpan83 : ∀ i, 239359 ≤ i → i < 243859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h239859 : i < 239859
  · exact pchRange589 i (by omega) h239859
  by_cases h240359 : i < 240359
  · exact pchRange590 i (by omega) h240359
  by_cases h240859 : i < 240859
  · exact pchRange591 i (by omega) h240859
  by_cases h241359 : i < 241359
  · exact pchRange592 i (by omega) h241359
  by_cases h241859 : i < 241859
  · exact pchRange593 i (by omega) h241859
  by_cases h242359 : i < 242359
  · exact pchRange594 i (by omega) h242359
  by_cases h242859 : i < 242859
  · exact pchRange595 i (by omega) h242859
  by_cases h243359 : i < 243359
  · exact pchRange596 i (by omega) h243359
  exact pchRange597 i (by omega) (by omega)

end Ant
