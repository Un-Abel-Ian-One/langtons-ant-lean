import LplCerts.PeirceChain.Data

/-! Node checks 269359–273358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange649 : ∀ i, 269359 ≤ i → i < 269859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 269359 500 = true)

theorem pchRange650 : ∀ i, 269859 ≤ i → i < 270359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 269859 500 = true)

theorem pchRange651 : ∀ i, 270359 ≤ i → i < 270859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 270359 500 = true)

theorem pchRange652 : ∀ i, 270859 ≤ i → i < 271359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 270859 500 = true)

theorem pchRange653 : ∀ i, 271359 ≤ i → i < 271859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 271359 500 = true)

theorem pchRange654 : ∀ i, 271859 ≤ i → i < 272359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 271859 500 = true)

theorem pchRange655 : ∀ i, 272359 ≤ i → i < 272859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 272359 500 = true)

theorem pchRange656 : ∀ i, 272859 ≤ i → i < 273359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 272859 500 = true)

theorem pchSpan90 : ∀ i, 269359 ≤ i → i < 273359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h269859 : i < 269859
  · exact pchRange649 i (by omega) h269859
  by_cases h270359 : i < 270359
  · exact pchRange650 i (by omega) h270359
  by_cases h270859 : i < 270859
  · exact pchRange651 i (by omega) h270859
  by_cases h271359 : i < 271359
  · exact pchRange652 i (by omega) h271359
  by_cases h271859 : i < 271859
  · exact pchRange653 i (by omega) h271859
  by_cases h272359 : i < 272359
  · exact pchRange654 i (by omega) h272359
  by_cases h272859 : i < 272859
  · exact pchRange655 i (by omega) h272859
  exact pchRange656 i (by omega) (by omega)

end Ant
