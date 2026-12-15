import LplCerts.PeirceChain.Data

/-! Node checks 116517–122016 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange340 : ∀ i, 116517 ≤ i → i < 117017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 116517 500 = true)

theorem pchRange341 : ∀ i, 117017 ≤ i → i < 117517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 117017 500 = true)

theorem pchRange342 : ∀ i, 117517 ≤ i → i < 118017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 117517 500 = true)

theorem pchRange343 : ∀ i, 118017 ≤ i → i < 118517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 118017 500 = true)

theorem pchRange344 : ∀ i, 118517 ≤ i → i < 119017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 118517 500 = true)

theorem pchRange345 : ∀ i, 119017 ≤ i → i < 119517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 119017 500 = true)

theorem pchRange346 : ∀ i, 119517 ≤ i → i < 120017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 119517 500 = true)

theorem pchRange347 : ∀ i, 120017 ≤ i → i < 120517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 120017 500 = true)

theorem pchRange348 : ∀ i, 120517 ≤ i → i < 121017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 120517 500 = true)

theorem pchRange349 : ∀ i, 121017 ≤ i → i < 121517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 121017 500 = true)

theorem pchRange350 : ∀ i, 121517 ≤ i → i < 122017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 121517 500 = true)

theorem pchSpan56 : ∀ i, 116517 ≤ i → i < 122017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h117017 : i < 117017
  · exact pchRange340 i (by omega) h117017
  by_cases h117517 : i < 117517
  · exact pchRange341 i (by omega) h117517
  by_cases h118017 : i < 118017
  · exact pchRange342 i (by omega) h118017
  by_cases h118517 : i < 118517
  · exact pchRange343 i (by omega) h118517
  by_cases h119017 : i < 119017
  · exact pchRange344 i (by omega) h119017
  by_cases h119517 : i < 119517
  · exact pchRange345 i (by omega) h119517
  by_cases h120017 : i < 120017
  · exact pchRange346 i (by omega) h120017
  by_cases h120517 : i < 120517
  · exact pchRange347 i (by omega) h120517
  by_cases h121017 : i < 121017
  · exact pchRange348 i (by omega) h121017
  by_cases h121517 : i < 121517
  · exact pchRange349 i (by omega) h121517
  exact pchRange350 i (by omega) (by omega)

end Ant
