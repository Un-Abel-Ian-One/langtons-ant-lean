import LplCerts.PeirceChain.Data

/-! Node checks 152334–155512 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange413 : ∀ i, 152334 ≤ i → i < 152834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 152334 500 = true)

theorem pchRange414 : ∀ i, 152834 ≤ i → i < 153334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 152834 500 = true)

theorem pchRange415 : ∀ i, 153334 ≤ i → i < 153834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 153334 500 = true)

theorem pchRange416 : ∀ i, 153834 ≤ i → i < 154283 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 153834 449 = true)

theorem pchRange417 : ∀ i, 154283 ≤ i → i < 154513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 154283 230 = true)

theorem pchRange418 : ∀ i, 154513 ≤ i → i < 155013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 154513 500 = true)

theorem pchRange419 : ∀ i, 155013 ≤ i → i < 155513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 155013 500 = true)

theorem pchSpan64 : ∀ i, 152334 ≤ i → i < 155513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h152834 : i < 152834
  · exact pchRange413 i (by omega) h152834
  by_cases h153334 : i < 153334
  · exact pchRange414 i (by omega) h153334
  by_cases h153834 : i < 153834
  · exact pchRange415 i (by omega) h153834
  by_cases h154283 : i < 154283
  · exact pchRange416 i (by omega) h154283
  by_cases h154513 : i < 154513
  · exact pchRange417 i (by omega) h154513
  by_cases h155013 : i < 155013
  · exact pchRange418 i (by omega) h155013
  exact pchRange419 i (by omega) (by omega)

end Ant
