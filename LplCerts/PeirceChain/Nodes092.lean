import LplCerts.PeirceChain.Data

/-! Node checks 277359–281358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange665 : ∀ i, 277359 ≤ i → i < 277859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 277359 500 = true)

theorem pchRange666 : ∀ i, 277859 ≤ i → i < 278359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 277859 500 = true)

theorem pchRange667 : ∀ i, 278359 ≤ i → i < 278859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 278359 500 = true)

theorem pchRange668 : ∀ i, 278859 ≤ i → i < 279359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 278859 500 = true)

theorem pchRange669 : ∀ i, 279359 ≤ i → i < 279859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 279359 500 = true)

theorem pchRange670 : ∀ i, 279859 ≤ i → i < 280359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 279859 500 = true)

theorem pchRange671 : ∀ i, 280359 ≤ i → i < 280859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 280359 500 = true)

theorem pchRange672 : ∀ i, 280859 ≤ i → i < 281359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 280859 500 = true)

theorem pchSpan92 : ∀ i, 277359 ≤ i → i < 281359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h277859 : i < 277859
  · exact pchRange665 i (by omega) h277859
  by_cases h278359 : i < 278359
  · exact pchRange666 i (by omega) h278359
  by_cases h278859 : i < 278859
  · exact pchRange667 i (by omega) h278859
  by_cases h279359 : i < 279359
  · exact pchRange668 i (by omega) h279359
  by_cases h279859 : i < 279859
  · exact pchRange669 i (by omega) h279859
  by_cases h280359 : i < 280359
  · exact pchRange670 i (by omega) h280359
  by_cases h280859 : i < 280859
  · exact pchRange671 i (by omega) h280859
  exact pchRange672 i (by omega) (by omega)

end Ant
