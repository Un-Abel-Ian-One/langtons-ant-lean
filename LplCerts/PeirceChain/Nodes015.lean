import LplCerts.PeirceChain.Data

/-! Node checks 10517–12334 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange75 : ∀ i, 10517 ≤ i → i < 10542 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10517 25 = true)

theorem pchRange76 : ∀ i, 10542 ≤ i → i < 11042 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10542 500 = true)

theorem pchRange77 : ∀ i, 11042 ≤ i → i < 11542 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 11042 500 = true)

theorem pchRange78 : ∀ i, 11542 ≤ i → i < 11888 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 11542 346 = true)

theorem pchRange79 : ∀ i, 11888 ≤ i → i < 12335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 11888 447 = true)

theorem pchSpan15 : ∀ i, 10517 ≤ i → i < 12335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h10542 : i < 10542
  · exact pchRange75 i (by omega) h10542
  by_cases h11042 : i < 11042
  · exact pchRange76 i (by omega) h11042
  by_cases h11542 : i < 11542
  · exact pchRange77 i (by omega) h11542
  by_cases h11888 : i < 11888
  · exact pchRange78 i (by omega) h11888
  exact pchRange79 i (by omega) (by omega)

end Ant
