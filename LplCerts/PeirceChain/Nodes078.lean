import LplCerts.PeirceChain.Data

/-! Node checks 216359–220358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange543 : ∀ i, 216359 ≤ i → i < 216859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 216359 500 = true)

theorem pchRange544 : ∀ i, 216859 ≤ i → i < 217359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 216859 500 = true)

theorem pchRange545 : ∀ i, 217359 ≤ i → i < 217859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 217359 500 = true)

theorem pchRange546 : ∀ i, 217859 ≤ i → i < 218359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 217859 500 = true)

theorem pchRange547 : ∀ i, 218359 ≤ i → i < 218859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 218359 500 = true)

theorem pchRange548 : ∀ i, 218859 ≤ i → i < 219359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 218859 500 = true)

theorem pchRange549 : ∀ i, 219359 ≤ i → i < 219859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 219359 500 = true)

theorem pchRange550 : ∀ i, 219859 ≤ i → i < 220359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 219859 500 = true)

theorem pchSpan78 : ∀ i, 216359 ≤ i → i < 220359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h216859 : i < 216859
  · exact pchRange543 i (by omega) h216859
  by_cases h217359 : i < 217359
  · exact pchRange544 i (by omega) h217359
  by_cases h217859 : i < 217859
  · exact pchRange545 i (by omega) h217859
  by_cases h218359 : i < 218359
  · exact pchRange546 i (by omega) h218359
  by_cases h218859 : i < 218859
  · exact pchRange547 i (by omega) h218859
  by_cases h219359 : i < 219359
  · exact pchRange548 i (by omega) h219359
  by_cases h219859 : i < 219859
  · exact pchRange549 i (by omega) h219859
  exact pchRange550 i (by omega) (by omega)

end Ant
