import LplCerts.PeirceChain.Data

/-! Node checks 28876–30282 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange132 : ∀ i, 28876 ≤ i → i < 29119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 28876 243 = true)

theorem pchRange133 : ∀ i, 29119 ≤ i → i < 29329 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 29119 210 = true)

theorem pchRange134 : ∀ i, 29329 ≤ i → i < 29806 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 29329 477 = true)

theorem pchRange135 : ∀ i, 29806 ≤ i → i < 30131 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 29806 325 = true)

theorem pchRange136 : ∀ i, 30131 ≤ i → i < 30283 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30131 152 = true)

theorem pchSpan26 : ∀ i, 28876 ≤ i → i < 30283 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h29119 : i < 29119
  · exact pchRange132 i (by omega) h29119
  by_cases h29329 : i < 29329
  · exact pchRange133 i (by omega) h29329
  by_cases h29806 : i < 29806
  · exact pchRange134 i (by omega) h29806
  by_cases h30131 : i < 30131
  · exact pchRange135 i (by omega) h30131
  exact pchRange136 i (by omega) (by omega)

end Ant
