import LplCerts.PeirceChain.Data

/-! Node checks 256859–261358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange624 : ∀ i, 256859 ≤ i → i < 257359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 256859 500 = true)

theorem pchRange625 : ∀ i, 257359 ≤ i → i < 257859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 257359 500 = true)

theorem pchRange626 : ∀ i, 257859 ≤ i → i < 258359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 257859 500 = true)

theorem pchRange627 : ∀ i, 258359 ≤ i → i < 258859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 258359 500 = true)

theorem pchRange628 : ∀ i, 258859 ≤ i → i < 259359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 258859 500 = true)

theorem pchRange629 : ∀ i, 259359 ≤ i → i < 259859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 259359 500 = true)

theorem pchRange630 : ∀ i, 259859 ≤ i → i < 260359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 259859 500 = true)

theorem pchRange631 : ∀ i, 260359 ≤ i → i < 260859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 260359 500 = true)

theorem pchRange632 : ∀ i, 260859 ≤ i → i < 261359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 260859 500 = true)

theorem pchSpan87 : ∀ i, 256859 ≤ i → i < 261359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h257359 : i < 257359
  · exact pchRange624 i (by omega) h257359
  by_cases h257859 : i < 257859
  · exact pchRange625 i (by omega) h257859
  by_cases h258359 : i < 258359
  · exact pchRange626 i (by omega) h258359
  by_cases h258859 : i < 258859
  · exact pchRange627 i (by omega) h258859
  by_cases h259359 : i < 259359
  · exact pchRange628 i (by omega) h259359
  by_cases h259859 : i < 259859
  · exact pchRange629 i (by omega) h259859
  by_cases h260359 : i < 260359
  · exact pchRange630 i (by omega) h260359
  by_cases h260859 : i < 260859
  · exact pchRange631 i (by omega) h260859
  exact pchRange632 i (by omega) (by omega)

end Ant
