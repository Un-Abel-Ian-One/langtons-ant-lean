import LplCerts.PeirceChain.Data

/-! Node checks 87575–90933 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange278 : ∀ i, 87575 ≤ i → i < 88075 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 87575 500 = true)

theorem pchRange279 : ∀ i, 88075 ≤ i → i < 88366 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 88075 291 = true)

theorem pchRange280 : ∀ i, 88366 ≤ i → i < 88434 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 88366 68 = true)

theorem pchRange281 : ∀ i, 88434 ≤ i → i < 88934 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 88434 500 = true)

theorem pchRange282 : ∀ i, 88934 ≤ i → i < 89434 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 88934 500 = true)

theorem pchRange283 : ∀ i, 89434 ≤ i → i < 89934 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 89434 500 = true)

theorem pchRange284 : ∀ i, 89934 ≤ i → i < 90434 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 89934 500 = true)

theorem pchRange285 : ∀ i, 90434 ≤ i → i < 90934 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 90434 500 = true)

theorem pchSpan48 : ∀ i, 87575 ≤ i → i < 90934 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h88075 : i < 88075
  · exact pchRange278 i (by omega) h88075
  by_cases h88366 : i < 88366
  · exact pchRange279 i (by omega) h88366
  by_cases h88434 : i < 88434
  · exact pchRange280 i (by omega) h88434
  by_cases h88934 : i < 88934
  · exact pchRange281 i (by omega) h88934
  by_cases h89434 : i < 89434
  · exact pchRange282 i (by omega) h89434
  by_cases h89934 : i < 89934
  · exact pchRange283 i (by omega) h89934
  by_cases h90434 : i < 90434
  · exact pchRange284 i (by omega) h90434
  exact pchRange285 i (by omega) (by omega)

end Ant
