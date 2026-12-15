import LplCerts.PeirceChain.Data

/-! Node checks 295359–298858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange701 : ∀ i, 295359 ≤ i → i < 295859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 295359 500 = true)

theorem pchRange702 : ∀ i, 295859 ≤ i → i < 296359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 295859 500 = true)

theorem pchRange703 : ∀ i, 296359 ≤ i → i < 296859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 296359 500 = true)

theorem pchRange704 : ∀ i, 296859 ≤ i → i < 297359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 296859 500 = true)

theorem pchRange705 : ∀ i, 297359 ≤ i → i < 297859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 297359 500 = true)

theorem pchRange706 : ∀ i, 297859 ≤ i → i < 298359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 297859 500 = true)

theorem pchRange707 : ∀ i, 298359 ≤ i → i < 298859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 298359 500 = true)

theorem pchSpan97 : ∀ i, 295359 ≤ i → i < 298859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h295859 : i < 295859
  · exact pchRange701 i (by omega) h295859
  by_cases h296359 : i < 296359
  · exact pchRange702 i (by omega) h296359
  by_cases h296859 : i < 296859
  · exact pchRange703 i (by omega) h296859
  by_cases h297359 : i < 297359
  · exact pchRange704 i (by omega) h297359
  by_cases h297859 : i < 297859
  · exact pchRange705 i (by omega) h297859
  by_cases h298359 : i < 298359
  · exact pchRange706 i (by omega) h298359
  exact pchRange707 i (by omega) (by omega)

end Ant
