import LplCerts.PeirceChain.Data

/-! Node checks 61534–62445 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange219 : ∀ i, 61534 ≤ i → i < 61716 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 61534 182 = true)

theorem pchRange220 : ∀ i, 61716 ≤ i → i < 61914 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 61716 198 = true)

theorem pchRange221 : ∀ i, 61914 ≤ i → i < 62241 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 61914 327 = true)

theorem pchRange222 : ∀ i, 62241 ≤ i → i < 62395 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 62241 154 = true)

theorem pchRange223 : ∀ i, 62395 ≤ i → i < 62446 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 62395 51 = true)

theorem pchSpan40 : ∀ i, 61534 ≤ i → i < 62446 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h61716 : i < 61716
  · exact pchRange219 i (by omega) h61716
  by_cases h61914 : i < 61914
  · exact pchRange220 i (by omega) h61914
  by_cases h62241 : i < 62241
  · exact pchRange221 i (by omega) h62241
  by_cases h62395 : i < 62395
  · exact pchRange222 i (by omega) h62395
  exact pchRange223 i (by omega) (by omega)

end Ant
