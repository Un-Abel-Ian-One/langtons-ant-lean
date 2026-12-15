import LplCerts.PeirceChain.Data

/-! Node checks 815–1276 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange15 : ∀ i, 815 ≤ i → i < 894 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 815 79 = true)

theorem pchRange16 : ∀ i, 894 ≤ i → i < 942 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 894 48 = true)

theorem pchRange17 : ∀ i, 942 ≤ i → i < 1018 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 942 76 = true)

theorem pchRange18 : ∀ i, 1018 ≤ i → i < 1112 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1018 94 = true)

theorem pchRange19 : ∀ i, 1112 ≤ i → i < 1277 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1112 165 = true)

theorem pchSpan3 : ∀ i, 815 ≤ i → i < 1277 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h894 : i < 894
  · exact pchRange15 i (by omega) h894
  by_cases h942 : i < 942
  · exact pchRange16 i (by omega) h942
  by_cases h1018 : i < 1018
  · exact pchRange17 i (by omega) h1018
  by_cases h1112 : i < 1112
  · exact pchRange18 i (by omega) h1112
  exact pchRange19 i (by omega) (by omega)

end Ant
