import LplCerts.PeirceChain.Data

/-! Node checks 5463–6289 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange50 : ∀ i, 5463 ≤ i → i < 5849 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 5463 386 = true)

theorem pchRange51 : ∀ i, 5849 ≤ i → i < 5988 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 5849 139 = true)

theorem pchRange52 : ∀ i, 5988 ≤ i → i < 6060 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 5988 72 = true)

theorem pchRange53 : ∀ i, 6060 ≤ i → i < 6250 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6060 190 = true)

theorem pchRange54 : ∀ i, 6250 ≤ i → i < 6290 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6250 40 = true)

theorem pchSpan10 : ∀ i, 5463 ≤ i → i < 6290 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h5849 : i < 5849
  · exact pchRange50 i (by omega) h5849
  by_cases h5988 : i < 5988
  · exact pchRange51 i (by omega) h5988
  by_cases h6060 : i < 6060
  · exact pchRange52 i (by omega) h6060
  by_cases h6250 : i < 6250
  · exact pchRange53 i (by omega) h6250
  exact pchRange54 i (by omega) (by omega)

end Ant
