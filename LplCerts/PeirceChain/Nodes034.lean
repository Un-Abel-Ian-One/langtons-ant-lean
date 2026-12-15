import LplCerts.PeirceChain.Data

/-! Node checks 45026–48503 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange180 : ∀ i, 45026 ≤ i → i < 45526 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 45026 500 = true)

theorem pchRange181 : ∀ i, 45526 ≤ i → i < 46026 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 45526 500 = true)

theorem pchRange182 : ∀ i, 46026 ≤ i → i < 46526 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 46026 500 = true)

theorem pchRange183 : ∀ i, 46526 ≤ i → i < 47026 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 46526 500 = true)

theorem pchRange184 : ∀ i, 47026 ≤ i → i < 47504 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 47026 478 = true)

theorem pchRange185 : ∀ i, 47504 ≤ i → i < 48004 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 47504 500 = true)

theorem pchRange186 : ∀ i, 48004 ≤ i → i < 48504 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 48004 500 = true)

theorem pchSpan34 : ∀ i, 45026 ≤ i → i < 48504 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h45526 : i < 45526
  · exact pchRange180 i (by omega) h45526
  by_cases h46026 : i < 46026
  · exact pchRange181 i (by omega) h46026
  by_cases h46526 : i < 46526
  · exact pchRange182 i (by omega) h46526
  by_cases h47026 : i < 47026
  · exact pchRange183 i (by omega) h47026
  by_cases h47504 : i < 47504
  · exact pchRange184 i (by omega) h47504
  by_cases h48004 : i < 48004
  · exact pchRange185 i (by omega) h48004
  exact pchRange186 i (by omega) (by omega)

end Ant
