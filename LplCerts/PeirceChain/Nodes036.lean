import LplCerts.PeirceChain.Data

/-! Node checks 50220–51045 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange192 : ∀ i, 50220 ≤ i → i < 50307 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 50220 87 = true)

theorem pchRange193 : ∀ i, 50307 ≤ i → i < 50370 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 50307 63 = true)

theorem pchRange194 : ∀ i, 50370 ≤ i → i < 50464 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 50370 94 = true)

theorem pchRange195 : ∀ i, 50464 ≤ i → i < 50546 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 50464 82 = true)

theorem pchRange196 : ∀ i, 50546 ≤ i → i < 51046 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 50546 500 = true)

theorem pchSpan36 : ∀ i, 50220 ≤ i → i < 51046 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h50307 : i < 50307
  · exact pchRange192 i (by omega) h50307
  by_cases h50370 : i < 50370
  · exact pchRange193 i (by omega) h50370
  by_cases h50464 : i < 50464
  · exact pchRange194 i (by omega) h50464
  by_cases h50546 : i < 50546
  · exact pchRange195 i (by omega) h50546
  exact pchRange196 i (by omega) (by omega)

end Ant
