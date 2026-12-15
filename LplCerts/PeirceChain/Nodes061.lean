import LplCerts.PeirceChain.Data

/-! Node checks 139269–141968 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange386 : ∀ i, 139269 ≤ i → i < 139769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 139269 500 = true)

theorem pchRange387 : ∀ i, 139769 ≤ i → i < 140269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 139769 500 = true)

theorem pchRange388 : ∀ i, 140269 ≤ i → i < 140769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 140269 500 = true)

theorem pchRange389 : ∀ i, 140769 ≤ i → i < 141269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 140769 500 = true)

theorem pchRange390 : ∀ i, 141269 ≤ i → i < 141769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 141269 500 = true)

theorem pchRange391 : ∀ i, 141769 ≤ i → i < 141969 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 141769 200 = true)

theorem pchSpan61 : ∀ i, 139269 ≤ i → i < 141969 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h139769 : i < 139769
  · exact pchRange386 i (by omega) h139769
  by_cases h140269 : i < 140269
  · exact pchRange387 i (by omega) h140269
  by_cases h140769 : i < 140769
  · exact pchRange388 i (by omega) h140769
  by_cases h141269 : i < 141269
  · exact pchRange389 i (by omega) h141269
  by_cases h141769 : i < 141769
  · exact pchRange390 i (by omega) h141769
  exact pchRange391 i (by omega) (by omega)

end Ant
