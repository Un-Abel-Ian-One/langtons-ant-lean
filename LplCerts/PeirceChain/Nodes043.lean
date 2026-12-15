import LplCerts.PeirceChain.Data

/-! Node checks 71921–73948 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange243 : ∀ i, 71921 ≤ i → i < 72421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 71921 500 = true)

theorem pchRange244 : ∀ i, 72421 ≤ i → i < 72921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 72421 500 = true)

theorem pchRange245 : ∀ i, 72921 ≤ i → i < 73421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 72921 500 = true)

theorem pchRange246 : ∀ i, 73421 ≤ i → i < 73725 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 73421 304 = true)

theorem pchRange247 : ∀ i, 73725 ≤ i → i < 73949 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 73725 224 = true)

theorem pchSpan43 : ∀ i, 71921 ≤ i → i < 73949 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h72421 : i < 72421
  · exact pchRange243 i (by omega) h72421
  by_cases h72921 : i < 72921
  · exact pchRange244 i (by omega) h72921
  by_cases h73421 : i < 73421
  · exact pchRange245 i (by omega) h73421
  by_cases h73725 : i < 73725
  · exact pchRange246 i (by omega) h73725
  exact pchRange247 i (by omega) (by omega)

end Ant
