import LplCerts.PeirceChain.Data

/-! Node checks 197859–201858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange506 : ∀ i, 197859 ≤ i → i < 198359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 197859 500 = true)

theorem pchRange507 : ∀ i, 198359 ≤ i → i < 198859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 198359 500 = true)

theorem pchRange508 : ∀ i, 198859 ≤ i → i < 199359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 198859 500 = true)

theorem pchRange509 : ∀ i, 199359 ≤ i → i < 199859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 199359 500 = true)

theorem pchRange510 : ∀ i, 199859 ≤ i → i < 200359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 199859 500 = true)

theorem pchRange511 : ∀ i, 200359 ≤ i → i < 200859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 200359 500 = true)

theorem pchRange512 : ∀ i, 200859 ≤ i → i < 201359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 200859 500 = true)

theorem pchRange513 : ∀ i, 201359 ≤ i → i < 201859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 201359 500 = true)

theorem pchSpan74 : ∀ i, 197859 ≤ i → i < 201859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h198359 : i < 198359
  · exact pchRange506 i (by omega) h198359
  by_cases h198859 : i < 198859
  · exact pchRange507 i (by omega) h198859
  by_cases h199359 : i < 199359
  · exact pchRange508 i (by omega) h199359
  by_cases h199859 : i < 199859
  · exact pchRange509 i (by omega) h199859
  by_cases h200359 : i < 200359
  · exact pchRange510 i (by omega) h200359
  by_cases h200859 : i < 200859
  · exact pchRange511 i (by omega) h200859
  by_cases h201359 : i < 201359
  · exact pchRange512 i (by omega) h201359
  exact pchRange513 i (by omega) (by omega)

end Ant
