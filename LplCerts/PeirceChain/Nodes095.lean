import LplCerts.PeirceChain.Data

/-! Node checks 288359–291858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange687 : ∀ i, 288359 ≤ i → i < 288859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 288359 500 = true)

theorem pchRange688 : ∀ i, 288859 ≤ i → i < 289359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 288859 500 = true)

theorem pchRange689 : ∀ i, 289359 ≤ i → i < 289859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 289359 500 = true)

theorem pchRange690 : ∀ i, 289859 ≤ i → i < 290359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 289859 500 = true)

theorem pchRange691 : ∀ i, 290359 ≤ i → i < 290859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 290359 500 = true)

theorem pchRange692 : ∀ i, 290859 ≤ i → i < 291359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 290859 500 = true)

theorem pchRange693 : ∀ i, 291359 ≤ i → i < 291859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 291359 500 = true)

theorem pchSpan95 : ∀ i, 288359 ≤ i → i < 291859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h288859 : i < 288859
  · exact pchRange687 i (by omega) h288859
  by_cases h289359 : i < 289359
  · exact pchRange688 i (by omega) h289359
  by_cases h289859 : i < 289859
  · exact pchRange689 i (by omega) h289859
  by_cases h290359 : i < 290359
  · exact pchRange690 i (by omega) h290359
  by_cases h290859 : i < 290859
  · exact pchRange691 i (by omega) h290859
  by_cases h291359 : i < 291359
  · exact pchRange692 i (by omega) h291359
  exact pchRange693 i (by omega) (by omega)

end Ant
