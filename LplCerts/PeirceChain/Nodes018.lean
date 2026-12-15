import LplCerts.PeirceChain.Data

/-! Node checks 15465–15864 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange90 : ∀ i, 15465 ≤ i → i < 15543 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15465 78 = true)

theorem pchRange91 : ∀ i, 15543 ≤ i → i < 15608 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15543 65 = true)

theorem pchRange92 : ∀ i, 15608 ≤ i → i < 15773 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15608 165 = true)

theorem pchRange93 : ∀ i, 15773 ≤ i → i < 15797 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15773 24 = true)

theorem pchRange94 : ∀ i, 15797 ≤ i → i < 15865 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15797 68 = true)

theorem pchSpan18 : ∀ i, 15465 ≤ i → i < 15865 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h15543 : i < 15543
  · exact pchRange90 i (by omega) h15543
  by_cases h15608 : i < 15608
  · exact pchRange91 i (by omega) h15608
  by_cases h15773 : i < 15773
  · exact pchRange92 i (by omega) h15773
  by_cases h15797 : i < 15797
  · exact pchRange93 i (by omega) h15797
  exact pchRange94 i (by omega) (by omega)

end Ant
