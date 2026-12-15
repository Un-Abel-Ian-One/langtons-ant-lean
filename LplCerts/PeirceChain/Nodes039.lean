import LplCerts.PeirceChain.Data

/-! Node checks 59353–61533 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange214 : ∀ i, 59353 ≤ i → i < 59853 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 59353 500 = true)

theorem pchRange215 : ∀ i, 59853 ≤ i → i < 60353 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 59853 500 = true)

theorem pchRange216 : ∀ i, 60353 ≤ i → i < 60853 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 60353 500 = true)

theorem pchRange217 : ∀ i, 60853 ≤ i → i < 61141 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 60853 288 = true)

theorem pchRange218 : ∀ i, 61141 ≤ i → i < 61534 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 61141 393 = true)

theorem pchSpan39 : ∀ i, 59353 ≤ i → i < 61534 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h59853 : i < 59853
  · exact pchRange214 i (by omega) h59853
  by_cases h60353 : i < 60353
  · exact pchRange215 i (by omega) h60353
  by_cases h60853 : i < 60853
  · exact pchRange216 i (by omega) h60853
  by_cases h61141 : i < 61141
  · exact pchRange217 i (by omega) h61141
  exact pchRange218 i (by omega) (by omega)

end Ant
