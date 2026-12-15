import LplCerts.PeirceChain.Data

/-! Node checks 7601–8970 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange60 : ∀ i, 7601 ≤ i → i < 7885 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 7601 284 = true)

theorem pchRange61 : ∀ i, 7885 ≤ i → i < 7944 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 7885 59 = true)

theorem pchRange62 : ∀ i, 7944 ≤ i → i < 8147 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 7944 203 = true)

theorem pchRange63 : ∀ i, 8147 ≤ i → i < 8647 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 8147 500 = true)

theorem pchRange64 : ∀ i, 8647 ≤ i → i < 8971 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 8647 324 = true)

theorem pchSpan12 : ∀ i, 7601 ≤ i → i < 8971 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h7885 : i < 7885
  · exact pchRange60 i (by omega) h7885
  by_cases h7944 : i < 7944
  · exact pchRange61 i (by omega) h7944
  by_cases h8147 : i < 8147
  · exact pchRange62 i (by omega) h8147
  by_cases h8647 : i < 8647
  · exact pchRange63 i (by omega) h8647
  exact pchRange64 i (by omega) (by omega)

end Ant
