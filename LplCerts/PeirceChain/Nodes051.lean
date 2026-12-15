import LplCerts.PeirceChain.Data

/-! Node checks 98896–101395 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange302 : ∀ i, 98896 ≤ i → i < 99396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 98896 500 = true)

theorem pchRange303 : ∀ i, 99396 ≤ i → i < 99896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 99396 500 = true)

theorem pchRange304 : ∀ i, 99896 ≤ i → i < 100396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 99896 500 = true)

theorem pchRange305 : ∀ i, 100396 ≤ i → i < 100896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 100396 500 = true)

theorem pchRange306 : ∀ i, 100896 ≤ i → i < 101396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 100896 500 = true)

theorem pchSpan51 : ∀ i, 98896 ≤ i → i < 101396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h99396 : i < 99396
  · exact pchRange302 i (by omega) h99396
  by_cases h99896 : i < 99896
  · exact pchRange303 i (by omega) h99896
  by_cases h100396 : i < 100396
  · exact pchRange304 i (by omega) h100396
  by_cases h100896 : i < 100896
  · exact pchRange305 i (by omega) h100896
  exact pchRange306 i (by omega) (by omega)

end Ant
