import LplCerts.PeirceChain.Data

/-! Node checks 155513–161512 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange420 : ∀ i, 155513 ≤ i → i < 156013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 155513 500 = true)

theorem pchRange421 : ∀ i, 156013 ≤ i → i < 156513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 156013 500 = true)

theorem pchRange422 : ∀ i, 156513 ≤ i → i < 157013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 156513 500 = true)

theorem pchRange423 : ∀ i, 157013 ≤ i → i < 157513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 157013 500 = true)

theorem pchRange424 : ∀ i, 157513 ≤ i → i < 158013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 157513 500 = true)

theorem pchRange425 : ∀ i, 158013 ≤ i → i < 158513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 158013 500 = true)

theorem pchRange426 : ∀ i, 158513 ≤ i → i < 159013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 158513 500 = true)

theorem pchRange427 : ∀ i, 159013 ≤ i → i < 159513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 159013 500 = true)

theorem pchRange428 : ∀ i, 159513 ≤ i → i < 160013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 159513 500 = true)

theorem pchRange429 : ∀ i, 160013 ≤ i → i < 160513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 160013 500 = true)

theorem pchRange430 : ∀ i, 160513 ≤ i → i < 161013 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 160513 500 = true)

theorem pchRange431 : ∀ i, 161013 ≤ i → i < 161513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 161013 500 = true)

theorem pchSpan65 : ∀ i, 155513 ≤ i → i < 161513 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h156013 : i < 156013
  · exact pchRange420 i (by omega) h156013
  by_cases h156513 : i < 156513
  · exact pchRange421 i (by omega) h156513
  by_cases h157013 : i < 157013
  · exact pchRange422 i (by omega) h157013
  by_cases h157513 : i < 157513
  · exact pchRange423 i (by omega) h157513
  by_cases h158013 : i < 158013
  · exact pchRange424 i (by omega) h158013
  by_cases h158513 : i < 158513
  · exact pchRange425 i (by omega) h158513
  by_cases h159013 : i < 159013
  · exact pchRange426 i (by omega) h159013
  by_cases h159513 : i < 159513
  · exact pchRange427 i (by omega) h159513
  by_cases h160013 : i < 160013
  · exact pchRange428 i (by omega) h160013
  by_cases h160513 : i < 160513
  · exact pchRange429 i (by omega) h160513
  by_cases h161013 : i < 161013
  · exact pchRange430 i (by omega) h161013
  exact pchRange431 i (by omega) (by omega)

end Ant
