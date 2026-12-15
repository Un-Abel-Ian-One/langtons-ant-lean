import LplCerts.PeirceChain.Data

/-! Node checks 105376–110718 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange316 : ∀ i, 105376 ≤ i → i < 105719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 105376 343 = true)

theorem pchRange317 : ∀ i, 105719 ≤ i → i < 106219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 105719 500 = true)

theorem pchRange318 : ∀ i, 106219 ≤ i → i < 106719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 106219 500 = true)

theorem pchRange319 : ∀ i, 106719 ≤ i → i < 107219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 106719 500 = true)

theorem pchRange320 : ∀ i, 107219 ≤ i → i < 107719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 107219 500 = true)

theorem pchRange321 : ∀ i, 107719 ≤ i → i < 108219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 107719 500 = true)

theorem pchRange322 : ∀ i, 108219 ≤ i → i < 108719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 108219 500 = true)

theorem pchRange323 : ∀ i, 108719 ≤ i → i < 109219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 108719 500 = true)

theorem pchRange324 : ∀ i, 109219 ≤ i → i < 109719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 109219 500 = true)

theorem pchRange325 : ∀ i, 109719 ≤ i → i < 110219 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 109719 500 = true)

theorem pchRange326 : ∀ i, 110219 ≤ i → i < 110719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 110219 500 = true)

theorem pchSpan53 : ∀ i, 105376 ≤ i → i < 110719 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h105719 : i < 105719
  · exact pchRange316 i (by omega) h105719
  by_cases h106219 : i < 106219
  · exact pchRange317 i (by omega) h106219
  by_cases h106719 : i < 106719
  · exact pchRange318 i (by omega) h106719
  by_cases h107219 : i < 107219
  · exact pchRange319 i (by omega) h107219
  by_cases h107719 : i < 107719
  · exact pchRange320 i (by omega) h107719
  by_cases h108219 : i < 108219
  · exact pchRange321 i (by omega) h108219
  by_cases h108719 : i < 108719
  · exact pchRange322 i (by omega) h108719
  by_cases h109219 : i < 109219
  · exact pchRange323 i (by omega) h109219
  by_cases h109719 : i < 109719
  · exact pchRange324 i (by omega) h109719
  by_cases h110219 : i < 110219
  · exact pchRange325 i (by omega) h110219
  exact pchRange326 i (by omega) (by omega)

end Ant
