import LplCerts.PeirceChain.Data

/-! Node checks 247859–252358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange606 : ∀ i, 247859 ≤ i → i < 248359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 247859 500 = true)

theorem pchRange607 : ∀ i, 248359 ≤ i → i < 248859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 248359 500 = true)

theorem pchRange608 : ∀ i, 248859 ≤ i → i < 249359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 248859 500 = true)

theorem pchRange609 : ∀ i, 249359 ≤ i → i < 249859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 249359 500 = true)

theorem pchRange610 : ∀ i, 249859 ≤ i → i < 250359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 249859 500 = true)

theorem pchRange611 : ∀ i, 250359 ≤ i → i < 250859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 250359 500 = true)

theorem pchRange612 : ∀ i, 250859 ≤ i → i < 251359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 250859 500 = true)

theorem pchRange613 : ∀ i, 251359 ≤ i → i < 251859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 251359 500 = true)

theorem pchRange614 : ∀ i, 251859 ≤ i → i < 252359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 251859 500 = true)

theorem pchSpan85 : ∀ i, 247859 ≤ i → i < 252359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h248359 : i < 248359
  · exact pchRange606 i (by omega) h248359
  by_cases h248859 : i < 248859
  · exact pchRange607 i (by omega) h248859
  by_cases h249359 : i < 249359
  · exact pchRange608 i (by omega) h249359
  by_cases h249859 : i < 249859
  · exact pchRange609 i (by omega) h249859
  by_cases h250359 : i < 250359
  · exact pchRange610 i (by omega) h250359
  by_cases h250859 : i < 250859
  · exact pchRange611 i (by omega) h250859
  by_cases h251359 : i < 251359
  · exact pchRange612 i (by omega) h251359
  by_cases h251859 : i < 251859
  · exact pchRange613 i (by omega) h251859
  exact pchRange614 i (by omega) (by omega)

end Ant
