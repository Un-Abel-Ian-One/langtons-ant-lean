import LplCerts.PeirceChain.Data

/-! Node checks 66921–71920 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange233 : ∀ i, 66921 ≤ i → i < 67421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 66921 500 = true)

theorem pchRange234 : ∀ i, 67421 ≤ i → i < 67921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 67421 500 = true)

theorem pchRange235 : ∀ i, 67921 ≤ i → i < 68421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 67921 500 = true)

theorem pchRange236 : ∀ i, 68421 ≤ i → i < 68921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 68421 500 = true)

theorem pchRange237 : ∀ i, 68921 ≤ i → i < 69421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 68921 500 = true)

theorem pchRange238 : ∀ i, 69421 ≤ i → i < 69921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 69421 500 = true)

theorem pchRange239 : ∀ i, 69921 ≤ i → i < 70421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 69921 500 = true)

theorem pchRange240 : ∀ i, 70421 ≤ i → i < 70921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 70421 500 = true)

theorem pchRange241 : ∀ i, 70921 ≤ i → i < 71421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 70921 500 = true)

theorem pchRange242 : ∀ i, 71421 ≤ i → i < 71921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 71421 500 = true)

theorem pchSpan42 : ∀ i, 66921 ≤ i → i < 71921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h67421 : i < 67421
  · exact pchRange233 i (by omega) h67421
  by_cases h67921 : i < 67921
  · exact pchRange234 i (by omega) h67921
  by_cases h68421 : i < 68421
  · exact pchRange235 i (by omega) h68421
  by_cases h68921 : i < 68921
  · exact pchRange236 i (by omega) h68921
  by_cases h69421 : i < 69421
  · exact pchRange237 i (by omega) h69421
  by_cases h69921 : i < 69921
  · exact pchRange238 i (by omega) h69921
  by_cases h70421 : i < 70421
  · exact pchRange239 i (by omega) h70421
  by_cases h70921 : i < 70921
  · exact pchRange240 i (by omega) h70921
  by_cases h71421 : i < 71421
  · exact pchRange241 i (by omega) h71421
  exact pchRange242 i (by omega) (by omega)

end Ant
