import LplCerts.PeirceChain.Data

/-! Node checks 12335–13895 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange80 : ∀ i, 12335 ≤ i → i < 12430 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 12335 95 = true)

theorem pchRange81 : ∀ i, 12430 ≤ i → i < 12512 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 12430 82 = true)

theorem pchRange82 : ∀ i, 12512 ≤ i → i < 12921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 12512 409 = true)

theorem pchRange83 : ∀ i, 12921 ≤ i → i < 13396 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 12921 475 = true)

theorem pchRange84 : ∀ i, 13396 ≤ i → i < 13896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 13396 500 = true)

theorem pchSpan16 : ∀ i, 12335 ≤ i → i < 13896 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h12430 : i < 12430
  · exact pchRange80 i (by omega) h12430
  by_cases h12512 : i < 12512
  · exact pchRange81 i (by omega) h12512
  by_cases h12921 : i < 12921
  · exact pchRange82 i (by omega) h12921
  by_cases h13396 : i < 13396
  · exact pchRange83 i (by omega) h13396
  exact pchRange84 i (by omega) (by omega)

end Ant
