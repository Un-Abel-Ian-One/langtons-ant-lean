import LplCerts.PeirceChain.Data

/-! Node checks 90934–95395 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange286 : ∀ i, 90934 ≤ i → i < 91434 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 90934 500 = true)

theorem pchRange287 : ∀ i, 91434 ≤ i → i < 91934 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 91434 500 = true)

theorem pchRange288 : ∀ i, 91934 ≤ i → i < 92396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 91934 462 = true)

theorem pchRange289 : ∀ i, 92396 ≤ i → i < 92896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 92396 500 = true)

theorem pchRange290 : ∀ i, 92896 ≤ i → i < 93396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 92896 500 = true)

theorem pchRange291 : ∀ i, 93396 ≤ i → i < 93896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 93396 500 = true)

theorem pchRange292 : ∀ i, 93896 ≤ i → i < 94396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 93896 500 = true)

theorem pchRange293 : ∀ i, 94396 ≤ i → i < 94896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 94396 500 = true)

theorem pchRange294 : ∀ i, 94896 ≤ i → i < 95396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 94896 500 = true)

theorem pchSpan49 : ∀ i, 90934 ≤ i → i < 95396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h91434 : i < 91434
  · exact pchRange286 i (by omega) h91434
  by_cases h91934 : i < 91934
  · exact pchRange287 i (by omega) h91934
  by_cases h92396 : i < 92396
  · exact pchRange288 i (by omega) h92396
  by_cases h92896 : i < 92896
  · exact pchRange289 i (by omega) h92896
  by_cases h93396 : i < 93396
  · exact pchRange290 i (by omega) h93396
  by_cases h93896 : i < 93896
  · exact pchRange291 i (by omega) h93896
  by_cases h94396 : i < 94396
  · exact pchRange292 i (by omega) h94396
  by_cases h94896 : i < 94896
  · exact pchRange293 i (by omega) h94896
  exact pchRange294 i (by omega) (by omega)

end Ant
