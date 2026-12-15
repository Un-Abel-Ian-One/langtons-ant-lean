import LplCerts.PeirceChain.Data

/-! Node checks 10168–10516 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange70 : ∀ i, 10168 ≤ i → i < 10345 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10168 177 = true)

theorem pchRange71 : ∀ i, 10345 ≤ i → i < 10376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10345 31 = true)

theorem pchRange72 : ∀ i, 10376 ≤ i → i < 10403 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10376 27 = true)

theorem pchRange73 : ∀ i, 10403 ≤ i → i < 10429 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10403 26 = true)

theorem pchRange74 : ∀ i, 10429 ≤ i → i < 10517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10429 88 = true)

theorem pchSpan14 : ∀ i, 10168 ≤ i → i < 10517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h10345 : i < 10345
  · exact pchRange70 i (by omega) h10345
  by_cases h10376 : i < 10376
  · exact pchRange71 i (by omega) h10376
  by_cases h10403 : i < 10403
  · exact pchRange72 i (by omega) h10403
  by_cases h10429 : i < 10429
  · exact pchRange73 i (by omega) h10429
  exact pchRange74 i (by omega) (by omega)

end Ant
