import LplCerts.PeirceChain.Data

/-! Node checks 113719–116516 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange333 : ∀ i, 113719 ≤ i → i < 114219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 113719 500 = true)

theorem pchRange334 : ∀ i, 114219 ≤ i → i < 114719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 114219 500 = true)

theorem pchRange335 : ∀ i, 114719 ≤ i → i < 115219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 114719 500 = true)

theorem pchRange336 : ∀ i, 115219 ≤ i → i < 115466 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 115219 247 = true)

theorem pchRange337 : ∀ i, 115466 ≤ i → i < 115517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 115466 51 = true)

theorem pchRange338 : ∀ i, 115517 ≤ i → i < 116017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 115517 500 = true)

theorem pchRange339 : ∀ i, 116017 ≤ i → i < 116517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 116017 500 = true)

theorem pchSpan55 : ∀ i, 113719 ≤ i → i < 116517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h114219 : i < 114219
  · exact pchRange333 i (by omega) h114219
  by_cases h114719 : i < 114719
  · exact pchRange334 i (by omega) h114719
  by_cases h115219 : i < 115219
  · exact pchRange335 i (by omega) h115219
  by_cases h115466 : i < 115466
  · exact pchRange336 i (by omega) h115466
  by_cases h115517 : i < 115517
  · exact pchRange337 i (by omega) h115517
  by_cases h116017 : i < 116017
  · exact pchRange338 i (by omega) h116017
  exact pchRange339 i (by omega) (by omega)

end Ant
