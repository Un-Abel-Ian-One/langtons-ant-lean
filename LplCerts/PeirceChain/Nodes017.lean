import LplCerts.PeirceChain.Data

/-! Node checks 13896–15464 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange85 : ∀ i, 13896 ≤ i → i < 14391 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 13896 495 = true)

theorem pchRange86 : ∀ i, 14391 ≤ i → i < 14544 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 14391 153 = true)

theorem pchRange87 : ∀ i, 14544 ≤ i → i < 14986 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 14544 442 = true)

theorem pchRange88 : ∀ i, 14986 ≤ i → i < 15238 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 14986 252 = true)

theorem pchRange89 : ∀ i, 15238 ≤ i → i < 15465 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15238 227 = true)

theorem pchSpan17 : ∀ i, 13896 ≤ i → i < 15465 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h14391 : i < 14391
  · exact pchRange85 i (by omega) h14391
  by_cases h14544 : i < 14544
  · exact pchRange86 i (by omega) h14544
  by_cases h14986 : i < 14986
  · exact pchRange87 i (by omega) h14986
  by_cases h15238 : i < 15238
  · exact pchRange88 i (by omega) h15238
  exact pchRange89 i (by omega) (by omega)

end Ant
