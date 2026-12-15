import LplCerts.PeirceChain.Data

/-! Node checks 512–814 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange10 : ∀ i, 512 ≤ i → i < 542 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 512 30 = true)

theorem pchRange11 : ∀ i, 542 ≤ i → i < 587 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 542 45 = true)

theorem pchRange12 : ∀ i, 587 ≤ i → i < 650 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 587 63 = true)

theorem pchRange13 : ∀ i, 650 ≤ i → i < 692 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 650 42 = true)

theorem pchRange14 : ∀ i, 692 ≤ i → i < 815 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 692 123 = true)

theorem pchSpan2 : ∀ i, 512 ≤ i → i < 815 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h542 : i < 542
  · exact pchRange10 i (by omega) h542
  by_cases h587 : i < 587
  · exact pchRange11 i (by omega) h587
  by_cases h650 : i < 650
  · exact pchRange12 i (by omega) h650
  by_cases h692 : i < 692
  · exact pchRange13 i (by omega) h692
  exact pchRange14 i (by omega) (by omega)

end Ant
