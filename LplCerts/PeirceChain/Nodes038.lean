import LplCerts.PeirceChain.Data

/-! Node checks 55384–59352 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange206 : ∀ i, 55384 ≤ i → i < 55884 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 55384 500 = true)

theorem pchRange207 : ∀ i, 55884 ≤ i → i < 56384 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 55884 500 = true)

theorem pchRange208 : ∀ i, 56384 ≤ i → i < 56884 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 56384 500 = true)

theorem pchRange209 : ∀ i, 56884 ≤ i → i < 57384 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 56884 500 = true)

theorem pchRange210 : ∀ i, 57384 ≤ i → i < 57884 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 57384 500 = true)

theorem pchRange211 : ∀ i, 57884 ≤ i → i < 58353 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 57884 469 = true)

theorem pchRange212 : ∀ i, 58353 ≤ i → i < 58853 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 58353 500 = true)

theorem pchRange213 : ∀ i, 58853 ≤ i → i < 59353 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 58853 500 = true)

theorem pchSpan38 : ∀ i, 55384 ≤ i → i < 59353 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h55884 : i < 55884
  · exact pchRange206 i (by omega) h55884
  by_cases h56384 : i < 56384
  · exact pchRange207 i (by omega) h56384
  by_cases h56884 : i < 56884
  · exact pchRange208 i (by omega) h56884
  by_cases h57384 : i < 57384
  · exact pchRange209 i (by omega) h57384
  by_cases h57884 : i < 57884
  · exact pchRange210 i (by omega) h57884
  by_cases h58353 : i < 58353
  · exact pchRange211 i (by omega) h58353
  by_cases h58853 : i < 58853
  · exact pchRange212 i (by omega) h58853
  exact pchRange213 i (by omega) (by omega)

end Ant
