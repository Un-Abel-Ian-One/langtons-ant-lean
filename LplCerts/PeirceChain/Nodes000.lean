import LplCerts.PeirceChain.Data

/-! Node checks 0–204 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange0 : ∀ i, 0 ≤ i → i < 30 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 0 30 = true)

theorem pchRange1 : ∀ i, 30 ≤ i → i < 64 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 30 34 = true)

theorem pchRange2 : ∀ i, 64 ≤ i → i < 113 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 64 49 = true)

theorem pchRange3 : ∀ i, 113 ≤ i → i < 167 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 113 54 = true)

theorem pchRange4 : ∀ i, 167 ≤ i → i < 205 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 167 38 = true)

theorem pchSpan0 : ∀ i, 0 ≤ i → i < 205 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h30 : i < 30
  · exact pchRange0 i (by omega) h30
  by_cases h64 : i < 64
  · exact pchRange1 i (by omega) h64
  by_cases h113 : i < 113
  · exact pchRange2 i (by omega) h113
  by_cases h167 : i < 167
  · exact pchRange3 i (by omega) h167
  exact pchRange4 i (by omega) (by omega)

end Ant
