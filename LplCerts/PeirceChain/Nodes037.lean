import LplCerts.PeirceChain.Data

/-! Node checks 51046–55383 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange197 : ∀ i, 51046 ≤ i → i < 51546 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 51046 500 = true)

theorem pchRange198 : ∀ i, 51546 ≤ i → i < 52046 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 51546 500 = true)

theorem pchRange199 : ∀ i, 52046 ≤ i → i < 52546 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 52046 500 = true)

theorem pchRange200 : ∀ i, 52546 ≤ i → i < 53046 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 52546 500 = true)

theorem pchRange201 : ∀ i, 53046 ≤ i → i < 53546 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 53046 500 = true)

theorem pchRange202 : ∀ i, 53546 ≤ i → i < 54046 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 53546 500 = true)

theorem pchRange203 : ∀ i, 54046 ≤ i → i < 54384 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 54046 338 = true)

theorem pchRange204 : ∀ i, 54384 ≤ i → i < 54884 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 54384 500 = true)

theorem pchRange205 : ∀ i, 54884 ≤ i → i < 55384 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 54884 500 = true)

theorem pchSpan37 : ∀ i, 51046 ≤ i → i < 55384 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h51546 : i < 51546
  · exact pchRange197 i (by omega) h51546
  by_cases h52046 : i < 52046
  · exact pchRange198 i (by omega) h52046
  by_cases h52546 : i < 52546
  · exact pchRange199 i (by omega) h52546
  by_cases h53046 : i < 53046
  · exact pchRange200 i (by omega) h53046
  by_cases h53546 : i < 53546
  · exact pchRange201 i (by omega) h53546
  by_cases h54046 : i < 54046
  · exact pchRange202 i (by omega) h54046
  by_cases h54384 : i < 54384
  · exact pchRange203 i (by omega) h54384
  by_cases h54884 : i < 54884
  · exact pchRange204 i (by omega) h54884
  exact pchRange205 i (by omega) (by omega)

end Ant
