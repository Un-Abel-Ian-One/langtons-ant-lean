import LplCerts.PeirceChain.Data

/-! Node checks 21921–22581 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange111 : ∀ i, 21921 ≤ i → i < 22244 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 21921 323 = true)

theorem pchRange112 : ∀ i, 22244 ≤ i → i < 22335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22244 91 = true)

theorem pchRange113 : ∀ i, 22335 ≤ i → i < 22486 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22335 151 = true)

theorem pchRange114 : ∀ i, 22486 ≤ i → i < 22507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22486 21 = true)

theorem pchRange115 : ∀ i, 22507 ≤ i → i < 22582 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 22507 75 = true)

theorem pchSpan22 : ∀ i, 21921 ≤ i → i < 22582 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h22244 : i < 22244
  · exact pchRange111 i (by omega) h22244
  by_cases h22335 : i < 22335
  · exact pchRange112 i (by omega) h22335
  by_cases h22486 : i < 22486
  · exact pchRange113 i (by omega) h22486
  by_cases h22507 : i < 22507
  · exact pchRange114 i (by omega) h22507
  exact pchRange115 i (by omega) (by omega)

end Ant
