import LplCerts.PeirceChain.Data

/-! Node checks 128817–133268 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange365 : ∀ i, 128817 ≤ i → i < 129269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 128817 452 = true)

theorem pchRange366 : ∀ i, 129269 ≤ i → i < 129769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 129269 500 = true)

theorem pchRange367 : ∀ i, 129769 ≤ i → i < 130269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 129769 500 = true)

theorem pchRange368 : ∀ i, 130269 ≤ i → i < 130769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 130269 500 = true)

theorem pchRange369 : ∀ i, 130769 ≤ i → i < 131269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 130769 500 = true)

theorem pchRange370 : ∀ i, 131269 ≤ i → i < 131769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 131269 500 = true)

theorem pchRange371 : ∀ i, 131769 ≤ i → i < 132269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 131769 500 = true)

theorem pchRange372 : ∀ i, 132269 ≤ i → i < 132769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 132269 500 = true)

theorem pchRange373 : ∀ i, 132769 ≤ i → i < 133269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 132769 500 = true)

theorem pchSpan59 : ∀ i, 128817 ≤ i → i < 133269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h129269 : i < 129269
  · exact pchRange365 i (by omega) h129269
  by_cases h129769 : i < 129769
  · exact pchRange366 i (by omega) h129769
  by_cases h130269 : i < 130269
  · exact pchRange367 i (by omega) h130269
  by_cases h130769 : i < 130769
  · exact pchRange368 i (by omega) h130769
  by_cases h131269 : i < 131269
  · exact pchRange369 i (by omega) h131269
  by_cases h131769 : i < 131769
  · exact pchRange370 i (by omega) h131769
  by_cases h132269 : i < 132269
  · exact pchRange371 i (by omega) h132269
  by_cases h132769 : i < 132769
  · exact pchRange372 i (by omega) h132769
  exact pchRange373 i (by omega) (by omega)

end Ant
