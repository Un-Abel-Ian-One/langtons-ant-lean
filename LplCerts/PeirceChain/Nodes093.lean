import LplCerts.PeirceChain.Data

/-! Node checks 281359–284858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange673 : ∀ i, 281359 ≤ i → i < 281859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 281359 500 = true)

theorem pchRange674 : ∀ i, 281859 ≤ i → i < 282359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 281859 500 = true)

theorem pchRange675 : ∀ i, 282359 ≤ i → i < 282859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 282359 500 = true)

theorem pchRange676 : ∀ i, 282859 ≤ i → i < 283359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 282859 500 = true)

theorem pchRange677 : ∀ i, 283359 ≤ i → i < 283859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 283359 500 = true)

theorem pchRange678 : ∀ i, 283859 ≤ i → i < 284359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 283859 500 = true)

theorem pchRange679 : ∀ i, 284359 ≤ i → i < 284859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 284359 500 = true)

theorem pchSpan93 : ∀ i, 281359 ≤ i → i < 284859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h281859 : i < 281859
  · exact pchRange673 i (by omega) h281859
  by_cases h282359 : i < 282359
  · exact pchRange674 i (by omega) h282359
  by_cases h282859 : i < 282859
  · exact pchRange675 i (by omega) h282859
  by_cases h283359 : i < 283359
  · exact pchRange676 i (by omega) h283359
  by_cases h283859 : i < 283859
  · exact pchRange677 i (by omega) h283859
  by_cases h284359 : i < 284359
  · exact pchRange678 i (by omega) h284359
  exact pchRange679 i (by omega) (by omega)

end Ant
