import LplCerts.PeirceChain.Data

/-! Node checks 188507–192358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange487 : ∀ i, 188507 ≤ i → i < 189007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 188507 500 = true)

theorem pchRange488 : ∀ i, 189007 ≤ i → i < 189359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 189007 352 = true)

theorem pchRange489 : ∀ i, 189359 ≤ i → i < 189859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 189359 500 = true)

theorem pchRange490 : ∀ i, 189859 ≤ i → i < 190359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 189859 500 = true)

theorem pchRange491 : ∀ i, 190359 ≤ i → i < 190859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 190359 500 = true)

theorem pchRange492 : ∀ i, 190859 ≤ i → i < 191359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 190859 500 = true)

theorem pchRange493 : ∀ i, 191359 ≤ i → i < 191859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 191359 500 = true)

theorem pchRange494 : ∀ i, 191859 ≤ i → i < 192359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 191859 500 = true)

theorem pchSpan72 : ∀ i, 188507 ≤ i → i < 192359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h189007 : i < 189007
  · exact pchRange487 i (by omega) h189007
  by_cases h189359 : i < 189359
  · exact pchRange488 i (by omega) h189359
  by_cases h189859 : i < 189859
  · exact pchRange489 i (by omega) h189859
  by_cases h190359 : i < 190359
  · exact pchRange490 i (by omega) h190359
  by_cases h190859 : i < 190859
  · exact pchRange491 i (by omega) h190859
  by_cases h191359 : i < 191359
  · exact pchRange492 i (by omega) h191359
  by_cases h191859 : i < 191859
  · exact pchRange493 i (by omega) h191859
  exact pchRange494 i (by omega) (by omega)

end Ant
