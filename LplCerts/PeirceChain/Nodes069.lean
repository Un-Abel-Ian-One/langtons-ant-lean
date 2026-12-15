import LplCerts.PeirceChain.Data

/-! Node checks 175208–178506 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange460 : ∀ i, 175208 ≤ i → i < 175708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 175208 500 = true)

theorem pchRange461 : ∀ i, 175708 ≤ i → i < 176208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 175708 500 = true)

theorem pchRange462 : ∀ i, 176208 ≤ i → i < 176708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 176208 500 = true)

theorem pchRange463 : ∀ i, 176708 ≤ i → i < 177208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 176708 500 = true)

theorem pchRange464 : ∀ i, 177208 ≤ i → i < 177708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 177208 500 = true)

theorem pchRange465 : ∀ i, 177708 ≤ i → i < 178007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 177708 299 = true)

theorem pchRange466 : ∀ i, 178007 ≤ i → i < 178507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 178007 500 = true)

theorem pchSpan69 : ∀ i, 175208 ≤ i → i < 178507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h175708 : i < 175708
  · exact pchRange460 i (by omega) h175708
  by_cases h176208 : i < 176208
  · exact pchRange461 i (by omega) h176208
  by_cases h176708 : i < 176708
  · exact pchRange462 i (by omega) h176708
  by_cases h177208 : i < 177208
  · exact pchRange463 i (by omega) h177208
  by_cases h177708 : i < 177708
  · exact pchRange464 i (by omega) h177708
  by_cases h178007 : i < 178007
  · exact pchRange465 i (by omega) h178007
  exact pchRange466 i (by omega) (by omega)

end Ant
