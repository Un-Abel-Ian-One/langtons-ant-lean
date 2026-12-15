import LplCerts.PeirceChain.Data

/-! Node checks 39122–39899 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange161 : ∀ i, 39122 ≤ i → i < 39278 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39122 156 = true)

theorem pchRange162 : ∀ i, 39278 ≤ i → i < 39688 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39278 410 = true)

theorem pchRange163 : ∀ i, 39688 ≤ i → i < 39742 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39688 54 = true)

theorem pchRange164 : ∀ i, 39742 ≤ i → i < 39874 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39742 132 = true)

theorem pchRange165 : ∀ i, 39874 ≤ i → i < 39900 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39874 26 = true)

theorem pchSpan31 : ∀ i, 39122 ≤ i → i < 39900 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h39278 : i < 39278
  · exact pchRange161 i (by omega) h39278
  by_cases h39688 : i < 39688
  · exact pchRange162 i (by omega) h39688
  by_cases h39742 : i < 39742
  · exact pchRange163 i (by omega) h39742
  by_cases h39874 : i < 39874
  · exact pchRange164 i (by omega) h39874
  exact pchRange165 i (by omega) (by omega)

end Ant
