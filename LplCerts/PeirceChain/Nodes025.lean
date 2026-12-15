import LplCerts.PeirceChain.Data

/-! Node checks 26376–28875 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange127 : ∀ i, 26376 ≤ i → i < 26876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 26376 500 = true)

theorem pchRange128 : ∀ i, 26876 ≤ i → i < 27376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 26876 500 = true)

theorem pchRange129 : ∀ i, 27376 ≤ i → i < 27876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 27376 500 = true)

theorem pchRange130 : ∀ i, 27876 ≤ i → i < 28376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 27876 500 = true)

theorem pchRange131 : ∀ i, 28376 ≤ i → i < 28876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 28376 500 = true)

theorem pchSpan25 : ∀ i, 26376 ≤ i → i < 28876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h26876 : i < 26876
  · exact pchRange127 i (by omega) h26876
  by_cases h27376 : i < 27376
  · exact pchRange128 i (by omega) h27376
  by_cases h27876 : i < 27876
  · exact pchRange129 i (by omega) h27876
  by_cases h28376 : i < 28376
  · exact pchRange130 i (by omega) h28376
  exact pchRange131 i (by omega) (by omega)

end Ant
