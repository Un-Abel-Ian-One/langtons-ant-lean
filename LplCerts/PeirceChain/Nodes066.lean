import LplCerts.PeirceChain.Data

/-! Node checks 161513–165512 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange432 : ∀ i, 161513 ≤ i → i < 162013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 161513 500 = true)

theorem pchRange433 : ∀ i, 162013 ≤ i → i < 162513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 162013 500 = true)

theorem pchRange434 : ∀ i, 162513 ≤ i → i < 163013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 162513 500 = true)

theorem pchRange435 : ∀ i, 163013 ≤ i → i < 163513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 163013 500 = true)

theorem pchRange436 : ∀ i, 163513 ≤ i → i < 164013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 163513 500 = true)

theorem pchRange437 : ∀ i, 164013 ≤ i → i < 164513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 164013 500 = true)

theorem pchRange438 : ∀ i, 164513 ≤ i → i < 165013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 164513 500 = true)

theorem pchRange439 : ∀ i, 165013 ≤ i → i < 165513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 165013 500 = true)

theorem pchSpan66 : ∀ i, 161513 ≤ i → i < 165513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h162013 : i < 162013
  · exact pchRange432 i (by omega) h162013
  by_cases h162513 : i < 162513
  · exact pchRange433 i (by omega) h162513
  by_cases h163013 : i < 163013
  · exact pchRange434 i (by omega) h163013
  by_cases h163513 : i < 163513
  · exact pchRange435 i (by omega) h163513
  by_cases h164013 : i < 164013
  · exact pchRange436 i (by omega) h164013
  by_cases h164513 : i < 164513
  · exact pchRange437 i (by omega) h164513
  by_cases h165013 : i < 165013
  · exact pchRange438 i (by omega) h165013
  exact pchRange439 i (by omega) (by omega)

end Ant
