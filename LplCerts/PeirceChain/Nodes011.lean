import LplCerts.PeirceChain.Data

/-! Node checks 6290–7600 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange55 : ∀ i, 6290 ≤ i → i < 6368 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6290 78 = true)

theorem pchRange56 : ∀ i, 6368 ≤ i → i < 6406 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6368 38 = true)

theorem pchRange57 : ∀ i, 6406 ≤ i → i < 6876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6406 470 = true)

theorem pchRange58 : ∀ i, 6876 ≤ i → i < 7202 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 6876 326 = true)

theorem pchRange59 : ∀ i, 7202 ≤ i → i < 7601 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 7202 399 = true)

theorem pchSpan11 : ∀ i, 6290 ≤ i → i < 7601 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h6368 : i < 6368
  · exact pchRange55 i (by omega) h6368
  by_cases h6406 : i < 6406
  · exact pchRange56 i (by omega) h6406
  by_cases h6876 : i < 6876
  · exact pchRange57 i (by omega) h6876
  by_cases h7202 : i < 7202
  · exact pchRange58 i (by omega) h7202
  exact pchRange59 i (by omega) (by omega)

end Ant
