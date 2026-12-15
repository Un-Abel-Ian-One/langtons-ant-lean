import LplCerts.PeirceChain.Data

/-! Node checks 30283–30618 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange137 : ∀ i, 30283 ≤ i → i < 30359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30283 76 = true)

theorem pchRange138 : ∀ i, 30359 ≤ i → i < 30498 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30359 139 = true)

theorem pchRange139 : ∀ i, 30498 ≤ i → i < 30523 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30498 25 = true)

theorem pchRange140 : ∀ i, 30523 ≤ i → i < 30589 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30523 66 = true)

theorem pchRange141 : ∀ i, 30589 ≤ i → i < 30619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30589 30 = true)

theorem pchSpan27 : ∀ i, 30283 ≤ i → i < 30619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h30359 : i < 30359
  · exact pchRange137 i (by omega) h30359
  by_cases h30498 : i < 30498
  · exact pchRange138 i (by omega) h30498
  by_cases h30523 : i < 30523
  · exact pchRange139 i (by omega) h30523
  by_cases h30589 : i < 30589
  · exact pchRange140 i (by omega) h30589
  exact pchRange141 i (by omega) (by omega)

end Ant
