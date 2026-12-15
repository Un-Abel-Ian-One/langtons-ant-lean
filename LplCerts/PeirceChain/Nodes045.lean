import LplCerts.PeirceChain.Data

/-! Node checks 75565–80120 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange253 : ∀ i, 75565 ≤ i → i < 76065 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 75565 500 = true)

theorem pchRange254 : ∀ i, 76065 ≤ i → i < 76565 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 76065 500 = true)

theorem pchRange255 : ∀ i, 76565 ≤ i → i < 77065 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 76565 500 = true)

theorem pchRange256 : ∀ i, 77065 ≤ i → i < 77565 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 77065 500 = true)

theorem pchRange257 : ∀ i, 77565 ≤ i → i < 78065 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 77565 500 = true)

theorem pchRange258 : ∀ i, 78065 ≤ i → i < 78565 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 78065 500 = true)

theorem pchRange259 : ∀ i, 78565 ≤ i → i < 79065 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 78565 500 = true)

theorem pchRange260 : ∀ i, 79065 ≤ i → i < 79121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 79065 56 = true)

theorem pchRange261 : ∀ i, 79121 ≤ i → i < 79621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 79121 500 = true)

theorem pchRange262 : ∀ i, 79621 ≤ i → i < 80121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 79621 500 = true)

theorem pchSpan45 : ∀ i, 75565 ≤ i → i < 80121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h76065 : i < 76065
  · exact pchRange253 i (by omega) h76065
  by_cases h76565 : i < 76565
  · exact pchRange254 i (by omega) h76565
  by_cases h77065 : i < 77065
  · exact pchRange255 i (by omega) h77065
  by_cases h77565 : i < 77565
  · exact pchRange256 i (by omega) h77565
  by_cases h78065 : i < 78065
  · exact pchRange257 i (by omega) h78065
  by_cases h78565 : i < 78565
  · exact pchRange258 i (by omega) h78565
  by_cases h79065 : i < 79065
  · exact pchRange259 i (by omega) h79065
  by_cases h79121 : i < 79121
  · exact pchRange260 i (by omega) h79121
  by_cases h79621 : i < 79621
  · exact pchRange261 i (by omega) h79621
  exact pchRange262 i (by omega) (by omega)

end Ant
