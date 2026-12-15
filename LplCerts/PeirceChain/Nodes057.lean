import LplCerts.PeirceChain.Data

/-! Node checks 122017–126016 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange351 : ∀ i, 122017 ≤ i → i < 122517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 122017 500 = true)

theorem pchRange352 : ∀ i, 122517 ≤ i → i < 123017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 122517 500 = true)

theorem pchRange353 : ∀ i, 123017 ≤ i → i < 123517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 123017 500 = true)

theorem pchRange354 : ∀ i, 123517 ≤ i → i < 124017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 123517 500 = true)

theorem pchRange355 : ∀ i, 124017 ≤ i → i < 124517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 124017 500 = true)

theorem pchRange356 : ∀ i, 124517 ≤ i → i < 125017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 124517 500 = true)

theorem pchRange357 : ∀ i, 125017 ≤ i → i < 125517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 125017 500 = true)

theorem pchRange358 : ∀ i, 125517 ≤ i → i < 126017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 125517 500 = true)

theorem pchSpan57 : ∀ i, 122017 ≤ i → i < 126017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h122517 : i < 122517
  · exact pchRange351 i (by omega) h122517
  by_cases h123017 : i < 123017
  · exact pchRange352 i (by omega) h123017
  by_cases h123517 : i < 123517
  · exact pchRange353 i (by omega) h123517
  by_cases h124017 : i < 124017
  · exact pchRange354 i (by omega) h124017
  by_cases h124517 : i < 124517
  · exact pchRange355 i (by omega) h124517
  by_cases h125017 : i < 125017
  · exact pchRange356 i (by omega) h125017
  by_cases h125517 : i < 125517
  · exact pchRange357 i (by omega) h125517
  exact pchRange358 i (by omega) (by omega)

end Ant
