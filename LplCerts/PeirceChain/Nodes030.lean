import LplCerts.PeirceChain.Data

/-! Node checks 36777–39121 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange156 : ∀ i, 36777 ≤ i → i < 37277 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 36777 500 = true)

theorem pchRange157 : ∀ i, 37277 ≤ i → i < 37765 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 37277 488 = true)

theorem pchRange158 : ∀ i, 37765 ≤ i → i < 38265 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 37765 500 = true)

theorem pchRange159 : ∀ i, 38265 ≤ i → i < 38622 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 38265 357 = true)

theorem pchRange160 : ∀ i, 38622 ≤ i → i < 39122 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 38622 500 = true)

theorem pchSpan30 : ∀ i, 36777 ≤ i → i < 39122 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h37277 : i < 37277
  · exact pchRange156 i (by omega) h37277
  by_cases h37765 : i < 37765
  · exact pchRange157 i (by omega) h37765
  by_cases h38265 : i < 38265
  · exact pchRange158 i (by omega) h38265
  by_cases h38622 : i < 38622
  · exact pchRange159 i (by omega) h38622
  exact pchRange160 i (by omega) (by omega)

end Ant
