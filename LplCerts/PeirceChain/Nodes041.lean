import LplCerts.PeirceChain.Data

/-! Node checks 62446–66920 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange224 : ∀ i, 62446 ≤ i → i < 62946 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 62446 500 = true)

theorem pchRange225 : ∀ i, 62946 ≤ i → i < 63446 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 62946 500 = true)

theorem pchRange226 : ∀ i, 63446 ≤ i → i < 63946 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 63446 500 = true)

theorem pchRange227 : ∀ i, 63946 ≤ i → i < 64446 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 63946 500 = true)

theorem pchRange228 : ∀ i, 64446 ≤ i → i < 64946 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 64446 500 = true)

theorem pchRange229 : ∀ i, 64946 ≤ i → i < 65446 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 64946 500 = true)

theorem pchRange230 : ∀ i, 65446 ≤ i → i < 65946 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 65446 500 = true)

theorem pchRange231 : ∀ i, 65946 ≤ i → i < 66421 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 65946 475 = true)

theorem pchRange232 : ∀ i, 66421 ≤ i → i < 66921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 66421 500 = true)

theorem pchSpan41 : ∀ i, 62446 ≤ i → i < 66921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h62946 : i < 62946
  · exact pchRange224 i (by omega) h62946
  by_cases h63446 : i < 63446
  · exact pchRange225 i (by omega) h63446
  by_cases h63946 : i < 63946
  · exact pchRange226 i (by omega) h63946
  by_cases h64446 : i < 64446
  · exact pchRange227 i (by omega) h64446
  by_cases h64946 : i < 64946
  · exact pchRange228 i (by omega) h64946
  by_cases h65446 : i < 65446
  · exact pchRange229 i (by omega) h65446
  by_cases h65946 : i < 65946
  · exact pchRange230 i (by omega) h65946
  by_cases h66421 : i < 66421
  · exact pchRange231 i (by omega) h66421
  exact pchRange232 i (by omega) (by omega)

end Ant
