import LplCerts.PeirceChain.Data

/-! Node checks 265359–269358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange641 : ∀ i, 265359 ≤ i → i < 265859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 265359 500 = true)

theorem pchRange642 : ∀ i, 265859 ≤ i → i < 266359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 265859 500 = true)

theorem pchRange643 : ∀ i, 266359 ≤ i → i < 266859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 266359 500 = true)

theorem pchRange644 : ∀ i, 266859 ≤ i → i < 267359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 266859 500 = true)

theorem pchRange645 : ∀ i, 267359 ≤ i → i < 267859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 267359 500 = true)

theorem pchRange646 : ∀ i, 267859 ≤ i → i < 268359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 267859 500 = true)

theorem pchRange647 : ∀ i, 268359 ≤ i → i < 268859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 268359 500 = true)

theorem pchRange648 : ∀ i, 268859 ≤ i → i < 269359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 268859 500 = true)

theorem pchSpan89 : ∀ i, 265359 ≤ i → i < 269359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h265859 : i < 265859
  · exact pchRange641 i (by omega) h265859
  by_cases h266359 : i < 266359
  · exact pchRange642 i (by omega) h266359
  by_cases h266859 : i < 266859
  · exact pchRange643 i (by omega) h266859
  by_cases h267359 : i < 267359
  · exact pchRange644 i (by omega) h267359
  by_cases h267859 : i < 267859
  · exact pchRange645 i (by omega) h267859
  by_cases h268359 : i < 268359
  · exact pchRange646 i (by omega) h268359
  by_cases h268859 : i < 268859
  · exact pchRange647 i (by omega) h268859
  exact pchRange648 i (by omega) (by omega)

end Ant
