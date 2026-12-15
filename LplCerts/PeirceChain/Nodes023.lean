import LplCerts.PeirceChain.Data

/-! Node checks 22582–24694 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange116 : ∀ i, 22582 ≤ i → i < 22609 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22582 27 = true)

theorem pchRange117 : ∀ i, 22609 ≤ i → i < 22695 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22609 86 = true)

theorem pchRange118 : ∀ i, 22695 ≤ i → i < 23195 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22695 500 = true)

theorem pchRange119 : ∀ i, 23195 ≤ i → i < 23695 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 23195 500 = true)

theorem pchRange120 : ∀ i, 23695 ≤ i → i < 24195 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 23695 500 = true)

theorem pchRange121 : ∀ i, 24195 ≤ i → i < 24695 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 24195 500 = true)

theorem pchSpan23 : ∀ i, 22582 ≤ i → i < 24695 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h22609 : i < 22609
  · exact pchRange116 i (by omega) h22609
  by_cases h22695 : i < 22695
  · exact pchRange117 i (by omega) h22695
  by_cases h23195 : i < 23195
  · exact pchRange118 i (by omega) h23195
  by_cases h23695 : i < 23695
  · exact pchRange119 i (by omega) h23695
  by_cases h24195 : i < 24195
  · exact pchRange120 i (by omega) h24195
  exact pchRange121 i (by omega) (by omega)

end Ant
