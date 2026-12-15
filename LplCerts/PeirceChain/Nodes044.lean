import LplCerts.PeirceChain.Data

/-! Node checks 73949–75564 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange248 : ∀ i, 73949 ≤ i → i < 74163 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 73949 214 = true)

theorem pchRange249 : ∀ i, 74163 ≤ i → i < 74658 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 74163 495 = true)

theorem pchRange250 : ∀ i, 74658 ≤ i → i < 74980 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 74658 322 = true)

theorem pchRange251 : ∀ i, 74980 ≤ i → i < 75065 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 74980 85 = true)

theorem pchRange252 : ∀ i, 75065 ≤ i → i < 75565 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 75065 500 = true)

theorem pchSpan44 : ∀ i, 73949 ≤ i → i < 75565 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h74163 : i < 74163
  · exact pchRange248 i (by omega) h74163
  by_cases h74658 : i < 74658
  · exact pchRange249 i (by omega) h74658
  by_cases h74980 : i < 74980
  · exact pchRange250 i (by omega) h74980
  by_cases h75065 : i < 75065
  · exact pchRange251 i (by omega) h75065
  exact pchRange252 i (by omega) (by omega)

end Ant
