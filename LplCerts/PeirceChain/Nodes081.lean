import LplCerts.PeirceChain.Data

/-! Node checks 230359–234358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange571 : ∀ i, 230359 ≤ i → i < 230859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 230359 500 = true)

theorem pchRange572 : ∀ i, 230859 ≤ i → i < 231359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 230859 500 = true)

theorem pchRange573 : ∀ i, 231359 ≤ i → i < 231859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 231359 500 = true)

theorem pchRange574 : ∀ i, 231859 ≤ i → i < 232359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 231859 500 = true)

theorem pchRange575 : ∀ i, 232359 ≤ i → i < 232859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 232359 500 = true)

theorem pchRange576 : ∀ i, 232859 ≤ i → i < 233359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 232859 500 = true)

theorem pchRange577 : ∀ i, 233359 ≤ i → i < 233859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 233359 500 = true)

theorem pchRange578 : ∀ i, 233859 ≤ i → i < 234359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 233859 500 = true)

theorem pchSpan81 : ∀ i, 230359 ≤ i → i < 234359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h230859 : i < 230859
  · exact pchRange571 i (by omega) h230859
  by_cases h231359 : i < 231359
  · exact pchRange572 i (by omega) h231359
  by_cases h231859 : i < 231859
  · exact pchRange573 i (by omega) h231859
  by_cases h232359 : i < 232359
  · exact pchRange574 i (by omega) h232359
  by_cases h232859 : i < 232859
  · exact pchRange575 i (by omega) h232859
  by_cases h233359 : i < 233359
  · exact pchRange576 i (by omega) h233359
  by_cases h233859 : i < 233859
  · exact pchRange577 i (by omega) h233859
  exact pchRange578 i (by omega) (by omega)

end Ant
