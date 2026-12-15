import LplCerts.PeirceChain.Data

/-! Node checks 30619–33821 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange142 : ∀ i, 30619 ≤ i → i < 31119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30619 500 = true)

theorem pchRange143 : ∀ i, 31119 ≤ i → i < 31619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 31119 500 = true)

theorem pchRange144 : ∀ i, 31619 ≤ i → i < 32119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 31619 500 = true)

theorem pchRange145 : ∀ i, 32119 ≤ i → i < 32619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 32119 500 = true)

theorem pchRange146 : ∀ i, 32619 ≤ i → i < 33119 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 32619 500 = true)

theorem pchRange147 : ∀ i, 33119 ≤ i → i < 33619 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 33119 500 = true)

theorem pchRange148 : ∀ i, 33619 ≤ i → i < 33822 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 33619 203 = true)

theorem pchSpan28 : ∀ i, 30619 ≤ i → i < 33822 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h31119 : i < 31119
  · exact pchRange142 i (by omega) h31119
  by_cases h31619 : i < 31619
  · exact pchRange143 i (by omega) h31619
  by_cases h32119 : i < 32119
  · exact pchRange144 i (by omega) h32119
  by_cases h32619 : i < 32619
  · exact pchRange145 i (by omega) h32619
  by_cases h33119 : i < 33119
  · exact pchRange146 i (by omega) h33119
  by_cases h33619 : i < 33619
  · exact pchRange147 i (by omega) h33619
  exact pchRange148 i (by omega) (by omega)

end Ant
