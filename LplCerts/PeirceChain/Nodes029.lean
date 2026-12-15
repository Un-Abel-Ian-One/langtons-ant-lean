import LplCerts.PeirceChain.Data

/-! Node checks 33822–36776 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange149 : ∀ i, 33822 ≤ i → i < 33849 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 33822 27 = true)

theorem pchRange150 : ∀ i, 33849 ≤ i → i < 34349 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 33849 500 = true)

theorem pchRange151 : ∀ i, 34349 ≤ i → i < 34849 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 34349 500 = true)

theorem pchRange152 : ∀ i, 34849 ≤ i → i < 35349 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 34849 500 = true)

theorem pchRange153 : ∀ i, 35349 ≤ i → i < 35849 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 35349 500 = true)

theorem pchRange154 : ∀ i, 35849 ≤ i → i < 36277 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 35849 428 = true)

theorem pchRange155 : ∀ i, 36277 ≤ i → i < 36777 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 36277 500 = true)

theorem pchSpan29 : ∀ i, 33822 ≤ i → i < 36777 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h33849 : i < 33849
  · exact pchRange149 i (by omega) h33849
  by_cases h34349 : i < 34349
  · exact pchRange150 i (by omega) h34349
  by_cases h34849 : i < 34849
  · exact pchRange151 i (by omega) h34849
  by_cases h35349 : i < 35349
  · exact pchRange152 i (by omega) h35349
  by_cases h35849 : i < 35849
  · exact pchRange153 i (by omega) h35849
  by_cases h36277 : i < 36277
  · exact pchRange154 i (by omega) h36277
  exact pchRange155 i (by omega) (by omega)

end Ant
