import LplCerts.PeirceChain.Data

/-! Node checks 243859–247858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange598 : ∀ i, 243859 ≤ i → i < 244359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 243859 500 = true)

theorem pchRange599 : ∀ i, 244359 ≤ i → i < 244859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 244359 500 = true)

theorem pchRange600 : ∀ i, 244859 ≤ i → i < 245359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 244859 500 = true)

theorem pchRange601 : ∀ i, 245359 ≤ i → i < 245859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 245359 500 = true)

theorem pchRange602 : ∀ i, 245859 ≤ i → i < 246359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 245859 500 = true)

theorem pchRange603 : ∀ i, 246359 ≤ i → i < 246859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 246359 500 = true)

theorem pchRange604 : ∀ i, 246859 ≤ i → i < 247359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 246859 500 = true)

theorem pchRange605 : ∀ i, 247359 ≤ i → i < 247859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 247359 500 = true)

theorem pchSpan84 : ∀ i, 243859 ≤ i → i < 247859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h244359 : i < 244359
  · exact pchRange598 i (by omega) h244359
  by_cases h244859 : i < 244859
  · exact pchRange599 i (by omega) h244859
  by_cases h245359 : i < 245359
  · exact pchRange600 i (by omega) h245359
  by_cases h245859 : i < 245859
  · exact pchRange601 i (by omega) h245859
  by_cases h246359 : i < 246359
  · exact pchRange602 i (by omega) h246359
  by_cases h246859 : i < 246859
  · exact pchRange603 i (by omega) h246859
  by_cases h247359 : i < 247359
  · exact pchRange604 i (by omega) h247359
  exact pchRange605 i (by omega) (by omega)

end Ant
