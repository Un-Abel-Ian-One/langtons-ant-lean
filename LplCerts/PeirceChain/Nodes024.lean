import LplCerts.PeirceChain.Data

/-! Node checks 24695–26375 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange122 : ∀ i, 24695 ≤ i → i < 25195 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 24695 500 = true)

theorem pchRange123 : ∀ i, 25195 ≤ i → i < 25373 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 25195 178 = true)

theorem pchRange124 : ∀ i, 25373 ≤ i → i < 25440 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 25373 67 = true)

theorem pchRange125 : ∀ i, 25440 ≤ i → i < 25876 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 25440 436 = true)

theorem pchRange126 : ∀ i, 25876 ≤ i → i < 26376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 25876 500 = true)

theorem pchSpan24 : ∀ i, 24695 ≤ i → i < 26376 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h25195 : i < 25195
  · exact pchRange122 i (by omega) h25195
  by_cases h25373 : i < 25373
  · exact pchRange123 i (by omega) h25373
  by_cases h25440 : i < 25440
  · exact pchRange124 i (by omega) h25440
  by_cases h25876 : i < 25876
  · exact pchRange125 i (by omega) h25876
  exact pchRange126 i (by omega) (by omega)

end Ant
