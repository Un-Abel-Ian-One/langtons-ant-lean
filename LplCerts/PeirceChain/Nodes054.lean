import LplCerts.PeirceChain.Data

/-! Node checks 110719–113718 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange327 : ∀ i, 110719 ≤ i → i < 111219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 110719 500 = true)

theorem pchRange328 : ∀ i, 111219 ≤ i → i < 111719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 111219 500 = true)

theorem pchRange329 : ∀ i, 111719 ≤ i → i < 112219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 111719 500 = true)

theorem pchRange330 : ∀ i, 112219 ≤ i → i < 112719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 112219 500 = true)

theorem pchRange331 : ∀ i, 112719 ≤ i → i < 113219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 112719 500 = true)

theorem pchRange332 : ∀ i, 113219 ≤ i → i < 113719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 113219 500 = true)

theorem pchSpan54 : ∀ i, 110719 ≤ i → i < 113719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h111219 : i < 111219
  · exact pchRange327 i (by omega) h111219
  by_cases h111719 : i < 111719
  · exact pchRange328 i (by omega) h111719
  by_cases h112219 : i < 112219
  · exact pchRange329 i (by omega) h112219
  by_cases h112719 : i < 112719
  · exact pchRange330 i (by omega) h112719
  by_cases h113219 : i < 113219
  · exact pchRange331 i (by omega) h113219
  exact pchRange332 i (by omega) (by omega)

end Ant
