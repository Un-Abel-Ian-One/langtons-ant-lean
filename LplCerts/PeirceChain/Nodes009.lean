import LplCerts.PeirceChain.Data

/-! Node checks 4373–5462 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange45 : ∀ i, 4373 ≤ i → i < 4540 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 4373 167 = true)

theorem pchRange46 : ∀ i, 4540 ≤ i → i < 4588 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 4540 48 = true)

theorem pchRange47 : ∀ i, 4588 ≤ i → i < 5010 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 4588 422 = true)

theorem pchRange48 : ∀ i, 5010 ≤ i → i < 5329 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 5010 319 = true)

theorem pchRange49 : ∀ i, 5329 ≤ i → i < 5463 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 5329 134 = true)

theorem pchSpan9 : ∀ i, 4373 ≤ i → i < 5463 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h4540 : i < 4540
  · exact pchRange45 i (by omega) h4540
  by_cases h4588 : i < 4588
  · exact pchRange46 i (by omega) h4588
  by_cases h5010 : i < 5010
  · exact pchRange47 i (by omega) h5010
  by_cases h5329 : i < 5329
  · exact pchRange48 i (by omega) h5329
  exact pchRange49 i (by omega) (by omega)

end Ant
