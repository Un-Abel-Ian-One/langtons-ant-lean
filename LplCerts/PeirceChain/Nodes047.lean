import LplCerts.PeirceChain.Data

/-! Node checks 85121–87574 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange273 : ∀ i, 85121 ≤ i → i < 85619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 85121 498 = true)

theorem pchRange274 : ∀ i, 85619 ≤ i → i < 86119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 85619 500 = true)

theorem pchRange275 : ∀ i, 86119 ≤ i → i < 86619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 86119 500 = true)

theorem pchRange276 : ∀ i, 86619 ≤ i → i < 87119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 86619 500 = true)

theorem pchRange277 : ∀ i, 87119 ≤ i → i < 87575 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 87119 456 = true)

theorem pchSpan47 : ∀ i, 85121 ≤ i → i < 87575 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h85619 : i < 85619
  · exact pchRange273 i (by omega) h85619
  by_cases h86119 : i < 86119
  · exact pchRange274 i (by omega) h86119
  by_cases h86619 : i < 86619
  · exact pchRange275 i (by omega) h86619
  by_cases h87119 : i < 87119
  · exact pchRange276 i (by omega) h87119
  exact pchRange277 i (by omega) (by omega)

end Ant
