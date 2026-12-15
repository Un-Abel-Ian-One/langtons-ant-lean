import LplCerts.PeirceChain.Data

/-! Node checks 261359–265358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange633 : ∀ i, 261359 ≤ i → i < 261859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 261359 500 = true)

theorem pchRange634 : ∀ i, 261859 ≤ i → i < 262359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 261859 500 = true)

theorem pchRange635 : ∀ i, 262359 ≤ i → i < 262859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 262359 500 = true)

theorem pchRange636 : ∀ i, 262859 ≤ i → i < 263359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 262859 500 = true)

theorem pchRange637 : ∀ i, 263359 ≤ i → i < 263859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 263359 500 = true)

theorem pchRange638 : ∀ i, 263859 ≤ i → i < 264359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 263859 500 = true)

theorem pchRange639 : ∀ i, 264359 ≤ i → i < 264859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 264359 500 = true)

theorem pchRange640 : ∀ i, 264859 ≤ i → i < 265359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 264859 500 = true)

theorem pchSpan88 : ∀ i, 261359 ≤ i → i < 265359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h261859 : i < 261859
  · exact pchRange633 i (by omega) h261859
  by_cases h262359 : i < 262359
  · exact pchRange634 i (by omega) h262359
  by_cases h262859 : i < 262859
  · exact pchRange635 i (by omega) h262859
  by_cases h263359 : i < 263359
  · exact pchRange636 i (by omega) h263359
  by_cases h263859 : i < 263859
  · exact pchRange637 i (by omega) h263859
  by_cases h264359 : i < 264359
  · exact pchRange638 i (by omega) h264359
  by_cases h264859 : i < 264859
  · exact pchRange639 i (by omega) h264859
  exact pchRange640 i (by omega) (by omega)

end Ant
