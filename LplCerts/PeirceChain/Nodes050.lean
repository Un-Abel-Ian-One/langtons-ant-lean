import LplCerts.PeirceChain.Data

/-! Node checks 95396–98895 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange295 : ∀ i, 95396 ≤ i → i < 95896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 95396 500 = true)

theorem pchRange296 : ∀ i, 95896 ≤ i → i < 96396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 95896 500 = true)

theorem pchRange297 : ∀ i, 96396 ≤ i → i < 96896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 96396 500 = true)

theorem pchRange298 : ∀ i, 96896 ≤ i → i < 97396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 96896 500 = true)

theorem pchRange299 : ∀ i, 97396 ≤ i → i < 97896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 97396 500 = true)

theorem pchRange300 : ∀ i, 97896 ≤ i → i < 98396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 97896 500 = true)

theorem pchRange301 : ∀ i, 98396 ≤ i → i < 98896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 98396 500 = true)

theorem pchSpan50 : ∀ i, 95396 ≤ i → i < 98896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h95896 : i < 95896
  · exact pchRange295 i (by omega) h95896
  by_cases h96396 : i < 96396
  · exact pchRange296 i (by omega) h96396
  by_cases h96896 : i < 96896
  · exact pchRange297 i (by omega) h96896
  by_cases h97396 : i < 97396
  · exact pchRange298 i (by omega) h97396
  by_cases h97896 : i < 97896
  · exact pchRange299 i (by omega) h97896
  by_cases h98396 : i < 98396
  · exact pchRange300 i (by omega) h98396
  exact pchRange301 i (by omega) (by omega)

end Ant
