import LplCerts.PeirceChain.Data

/-! Node checks 192359–197858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange495 : ∀ i, 192359 ≤ i → i < 192859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 192359 500 = true)

theorem pchRange496 : ∀ i, 192859 ≤ i → i < 193359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 192859 500 = true)

theorem pchRange497 : ∀ i, 193359 ≤ i → i < 193859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 193359 500 = true)

theorem pchRange498 : ∀ i, 193859 ≤ i → i < 194359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 193859 500 = true)

theorem pchRange499 : ∀ i, 194359 ≤ i → i < 194859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 194359 500 = true)

theorem pchRange500 : ∀ i, 194859 ≤ i → i < 195359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 194859 500 = true)

theorem pchRange501 : ∀ i, 195359 ≤ i → i < 195859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 195359 500 = true)

theorem pchRange502 : ∀ i, 195859 ≤ i → i < 196359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 195859 500 = true)

theorem pchRange503 : ∀ i, 196359 ≤ i → i < 196859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 196359 500 = true)

theorem pchRange504 : ∀ i, 196859 ≤ i → i < 197359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 196859 500 = true)

theorem pchRange505 : ∀ i, 197359 ≤ i → i < 197859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 197359 500 = true)

theorem pchSpan73 : ∀ i, 192359 ≤ i → i < 197859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h192859 : i < 192859
  · exact pchRange495 i (by omega) h192859
  by_cases h193359 : i < 193359
  · exact pchRange496 i (by omega) h193359
  by_cases h193859 : i < 193859
  · exact pchRange497 i (by omega) h193859
  by_cases h194359 : i < 194359
  · exact pchRange498 i (by omega) h194359
  by_cases h194859 : i < 194859
  · exact pchRange499 i (by omega) h194859
  by_cases h195359 : i < 195359
  · exact pchRange500 i (by omega) h195359
  by_cases h195859 : i < 195859
  · exact pchRange501 i (by omega) h195859
  by_cases h196359 : i < 196359
  · exact pchRange502 i (by omega) h196359
  by_cases h196859 : i < 196859
  · exact pchRange503 i (by omega) h196859
  by_cases h197359 : i < 197359
  · exact pchRange504 i (by omega) h197359
  exact pchRange505 i (by omega) (by omega)

end Ant
