import LplCerts.PeirceChain.Data

/-! Node checks 101396–105375 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange307 : ∀ i, 101396 ≤ i → i < 101815 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 101396 419 = true)

theorem pchRange308 : ∀ i, 101815 ≤ i → i < 101876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 101815 61 = true)

theorem pchRange309 : ∀ i, 101876 ≤ i → i < 102376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 101876 500 = true)

theorem pchRange310 : ∀ i, 102376 ≤ i → i < 102876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 102376 500 = true)

theorem pchRange311 : ∀ i, 102876 ≤ i → i < 103376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 102876 500 = true)

theorem pchRange312 : ∀ i, 103376 ≤ i → i < 103876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 103376 500 = true)

theorem pchRange313 : ∀ i, 103876 ≤ i → i < 104376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 103876 500 = true)

theorem pchRange314 : ∀ i, 104376 ≤ i → i < 104876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 104376 500 = true)

theorem pchRange315 : ∀ i, 104876 ≤ i → i < 105376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 104876 500 = true)

theorem pchSpan52 : ∀ i, 101396 ≤ i → i < 105376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h101815 : i < 101815
  · exact pchRange307 i (by omega) h101815
  by_cases h101876 : i < 101876
  · exact pchRange308 i (by omega) h101876
  by_cases h102376 : i < 102376
  · exact pchRange309 i (by omega) h102376
  by_cases h102876 : i < 102876
  · exact pchRange310 i (by omega) h102876
  by_cases h103376 : i < 103376
  · exact pchRange311 i (by omega) h103376
  by_cases h103876 : i < 103876
  · exact pchRange312 i (by omega) h103876
  by_cases h104376 : i < 104376
  · exact pchRange313 i (by omega) h104376
  by_cases h104876 : i < 104876
  · exact pchRange314 i (by omega) h104876
  exact pchRange315 i (by omega) (by omega)

end Ant
