import LplCerts.PeirceChain.Data

/-! Node checks 207359–211358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange525 : ∀ i, 207359 ≤ i → i < 207859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 207359 500 = true)

theorem pchRange526 : ∀ i, 207859 ≤ i → i < 208359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 207859 500 = true)

theorem pchRange527 : ∀ i, 208359 ≤ i → i < 208859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 208359 500 = true)

theorem pchRange528 : ∀ i, 208859 ≤ i → i < 209359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 208859 500 = true)

theorem pchRange529 : ∀ i, 209359 ≤ i → i < 209859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 209359 500 = true)

theorem pchRange530 : ∀ i, 209859 ≤ i → i < 210359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 209859 500 = true)

theorem pchRange531 : ∀ i, 210359 ≤ i → i < 210859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 210359 500 = true)

theorem pchRange532 : ∀ i, 210859 ≤ i → i < 211359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 210859 500 = true)

theorem pchSpan76 : ∀ i, 207359 ≤ i → i < 211359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h207859 : i < 207859
  · exact pchRange525 i (by omega) h207859
  by_cases h208359 : i < 208359
  · exact pchRange526 i (by omega) h208359
  by_cases h208859 : i < 208859
  · exact pchRange527 i (by omega) h208859
  by_cases h209359 : i < 209359
  · exact pchRange528 i (by omega) h209359
  by_cases h209859 : i < 209859
  · exact pchRange529 i (by omega) h209859
  by_cases h210359 : i < 210359
  · exact pchRange530 i (by omega) h210359
  by_cases h210859 : i < 210859
  · exact pchRange531 i (by omega) h210859
  exact pchRange532 i (by omega) (by omega)

end Ant
