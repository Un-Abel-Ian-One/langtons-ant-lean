import LplCerts.PeirceChain.Data

/-! Node checks 3471–4372 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange40 : ∀ i, 3471 ≤ i → i < 3504 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3471 33 = true)

theorem pchRange41 : ∀ i, 3504 ≤ i → i < 3698 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3504 194 = true)

theorem pchRange42 : ∀ i, 3698 ≤ i → i < 3944 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3698 246 = true)

theorem pchRange43 : ∀ i, 3944 ≤ i → i < 4240 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 3944 296 = true)

theorem pchRange44 : ∀ i, 4240 ≤ i → i < 4373 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 4240 133 = true)

theorem pchSpan8 : ∀ i, 3471 ≤ i → i < 4373 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h3504 : i < 3504
  · exact pchRange40 i (by omega) h3504
  by_cases h3698 : i < 3698
  · exact pchRange41 i (by omega) h3698
  by_cases h3944 : i < 3944
  · exact pchRange42 i (by omega) h3944
  by_cases h4240 : i < 4240
  · exact pchRange43 i (by omega) h4240
  exact pchRange44 i (by omega) (by omega)

end Ant
