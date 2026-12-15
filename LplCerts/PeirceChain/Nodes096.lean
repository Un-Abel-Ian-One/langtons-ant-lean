import LplCerts.PeirceChain.Data

/-! Node checks 291859–295358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange694 : ∀ i, 291859 ≤ i → i < 292359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 291859 500 = true)

theorem pchRange695 : ∀ i, 292359 ≤ i → i < 292859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 292359 500 = true)

theorem pchRange696 : ∀ i, 292859 ≤ i → i < 293359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 292859 500 = true)

theorem pchRange697 : ∀ i, 293359 ≤ i → i < 293859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 293359 500 = true)

theorem pchRange698 : ∀ i, 293859 ≤ i → i < 294359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 293859 500 = true)

theorem pchRange699 : ∀ i, 294359 ≤ i → i < 294859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 294359 500 = true)

theorem pchRange700 : ∀ i, 294859 ≤ i → i < 295359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 294859 500 = true)

theorem pchSpan96 : ∀ i, 291859 ≤ i → i < 295359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h292359 : i < 292359
  · exact pchRange694 i (by omega) h292359
  by_cases h292859 : i < 292859
  · exact pchRange695 i (by omega) h292859
  by_cases h293359 : i < 293359
  · exact pchRange696 i (by omega) h293359
  by_cases h293859 : i < 293859
  · exact pchRange697 i (by omega) h293859
  by_cases h294359 : i < 294359
  · exact pchRange698 i (by omega) h294359
  by_cases h294859 : i < 294859
  · exact pchRange699 i (by omega) h294859
  exact pchRange700 i (by omega) (by omega)

end Ant
