import LplCerts.PeirceChain.Data

/-! Node checks 8971–10167 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange65 : ∀ i, 8971 ≤ i → i < 9191 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 8971 220 = true)

theorem pchRange66 : ∀ i, 9191 ≤ i → i < 9590 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 9191 399 = true)

theorem pchRange67 : ∀ i, 9590 ≤ i → i < 9754 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 9590 164 = true)

theorem pchRange68 : ∀ i, 9754 ≤ i → i < 10058 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 9754 304 = true)

theorem pchRange69 : ∀ i, 10058 ≤ i → i < 10168 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 10058 110 = true)

theorem pchSpan13 : ∀ i, 8971 ≤ i → i < 10168 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h9191 : i < 9191
  · exact pchRange65 i (by omega) h9191
  by_cases h9590 : i < 9590
  · exact pchRange66 i (by omega) h9590
  by_cases h9754 : i < 9754
  · exact pchRange67 i (by omega) h9754
  by_cases h10058 : i < 10058
  · exact pchRange68 i (by omega) h10058
  exact pchRange69 i (by omega) (by omega)

end Ant
