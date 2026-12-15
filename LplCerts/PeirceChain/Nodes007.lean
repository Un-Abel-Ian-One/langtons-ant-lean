import LplCerts.PeirceChain.Data

/-! Node checks 2997–3470 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange35 : ∀ i, 2997 ≤ i → i < 3117 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2997 120 = true)

theorem pchRange36 : ∀ i, 3117 ≤ i → i < 3246 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3117 129 = true)

theorem pchRange37 : ∀ i, 3246 ≤ i → i < 3334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3246 88 = true)

theorem pchRange38 : ∀ i, 3334 ≤ i → i < 3370 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3334 36 = true)

theorem pchRange39 : ∀ i, 3370 ≤ i → i < 3471 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3370 101 = true)

theorem pchSpan7 : ∀ i, 2997 ≤ i → i < 3471 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h3117 : i < 3117
  · exact pchRange35 i (by omega) h3117
  by_cases h3246 : i < 3246
  · exact pchRange36 i (by omega) h3246
  by_cases h3334 : i < 3334
  · exact pchRange37 i (by omega) h3334
  by_cases h3370 : i < 3370
  · exact pchRange38 i (by omega) h3370
  exact pchRange39 i (by omega) (by omega)

end Ant
