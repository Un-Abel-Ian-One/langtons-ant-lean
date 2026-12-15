import LplCerts.PeirceChain.Data

/-! Node checks 1277–1627 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange20 : ∀ i, 1277 ≤ i → i < 1361 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1277 84 = true)

theorem pchRange21 : ∀ i, 1361 ≤ i → i < 1432 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1361 71 = true)

theorem pchRange22 : ∀ i, 1432 ≤ i → i < 1459 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1432 27 = true)

theorem pchRange23 : ∀ i, 1459 ≤ i → i < 1528 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1459 69 = true)

theorem pchRange24 : ∀ i, 1528 ≤ i → i < 1628 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1528 100 = true)

theorem pchSpan4 : ∀ i, 1277 ≤ i → i < 1628 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h1361 : i < 1361
  · exact pchRange20 i (by omega) h1361
  by_cases h1432 : i < 1432
  · exact pchRange21 i (by omega) h1432
  by_cases h1459 : i < 1459
  · exact pchRange22 i (by omega) h1459
  by_cases h1528 : i < 1528
  · exact pchRange23 i (by omega) h1528
  exact pchRange24 i (by omega) (by omega)

end Ant
