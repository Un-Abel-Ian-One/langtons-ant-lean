import LplCerts.PeirceChain.Data

/-! Node checks 165513–169207 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange440 : ∀ i, 165513 ≤ i → i < 166013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 165513 500 = true)

theorem pchRange441 : ∀ i, 166013 ≤ i → i < 166513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 166013 500 = true)

theorem pchRange442 : ∀ i, 166513 ≤ i → i < 166708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 166513 195 = true)

theorem pchRange443 : ∀ i, 166708 ≤ i → i < 167208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 166708 500 = true)

theorem pchRange444 : ∀ i, 167208 ≤ i → i < 167708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 167208 500 = true)

theorem pchRange445 : ∀ i, 167708 ≤ i → i < 168208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 167708 500 = true)

theorem pchRange446 : ∀ i, 168208 ≤ i → i < 168708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 168208 500 = true)

theorem pchRange447 : ∀ i, 168708 ≤ i → i < 169208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 168708 500 = true)

theorem pchSpan67 : ∀ i, 165513 ≤ i → i < 169208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h166013 : i < 166013
  · exact pchRange440 i (by omega) h166013
  by_cases h166513 : i < 166513
  · exact pchRange441 i (by omega) h166513
  by_cases h166708 : i < 166708
  · exact pchRange442 i (by omega) h166708
  by_cases h167208 : i < 167208
  · exact pchRange443 i (by omega) h167208
  by_cases h167708 : i < 167708
  · exact pchRange444 i (by omega) h167708
  by_cases h168208 : i < 168208
  · exact pchRange445 i (by omega) h168208
  by_cases h168708 : i < 168708
  · exact pchRange446 i (by omega) h168708
  exact pchRange447 i (by omega) (by omega)

end Ant
