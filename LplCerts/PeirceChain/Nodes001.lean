import LplCerts.PeirceChain.Data

/-! Node checks 205–511 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange5 : ∀ i, 205 ≤ i → i < 238 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 205 33 = true)

theorem pchRange6 : ∀ i, 238 ≤ i → i < 313 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 238 75 = true)

theorem pchRange7 : ∀ i, 313 ≤ i → i < 360 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 313 47 = true)

theorem pchRange8 : ∀ i, 360 ≤ i → i < 398 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 360 38 = true)

theorem pchRange9 : ∀ i, 398 ≤ i → i < 512 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 398 114 = true)

theorem pchSpan1 : ∀ i, 205 ≤ i → i < 512 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h238 : i < 238
  · exact pchRange5 i (by omega) h238
  by_cases h313 : i < 313
  · exact pchRange6 i (by omega) h313
  by_cases h360 : i < 360
  · exact pchRange7 i (by omega) h360
  by_cases h398 : i < 398
  · exact pchRange8 i (by omega) h398
  exact pchRange9 i (by omega) (by omega)

end Ant
