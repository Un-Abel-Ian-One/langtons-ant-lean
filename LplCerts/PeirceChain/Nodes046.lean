import LplCerts.PeirceChain.Data

/-! Node checks 80121–85120 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange263 : ∀ i, 80121 ≤ i → i < 80621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 80121 500 = true)

theorem pchRange264 : ∀ i, 80621 ≤ i → i < 81121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 80621 500 = true)

theorem pchRange265 : ∀ i, 81121 ≤ i → i < 81621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 81121 500 = true)

theorem pchRange266 : ∀ i, 81621 ≤ i → i < 82121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 81621 500 = true)

theorem pchRange267 : ∀ i, 82121 ≤ i → i < 82621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 82121 500 = true)

theorem pchRange268 : ∀ i, 82621 ≤ i → i < 83121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 82621 500 = true)

theorem pchRange269 : ∀ i, 83121 ≤ i → i < 83621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 83121 500 = true)

theorem pchRange270 : ∀ i, 83621 ≤ i → i < 84121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 83621 500 = true)

theorem pchRange271 : ∀ i, 84121 ≤ i → i < 84621 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 84121 500 = true)

theorem pchRange272 : ∀ i, 84621 ≤ i → i < 85121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 84621 500 = true)

theorem pchSpan46 : ∀ i, 80121 ≤ i → i < 85121 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h80621 : i < 80621
  · exact pchRange263 i (by omega) h80621
  by_cases h81121 : i < 81121
  · exact pchRange264 i (by omega) h81121
  by_cases h81621 : i < 81621
  · exact pchRange265 i (by omega) h81621
  by_cases h82121 : i < 82121
  · exact pchRange266 i (by omega) h82121
  by_cases h82621 : i < 82621
  · exact pchRange267 i (by omega) h82621
  by_cases h83121 : i < 83121
  · exact pchRange268 i (by omega) h83121
  by_cases h83621 : i < 83621
  · exact pchRange269 i (by omega) h83621
  by_cases h84121 : i < 84121
  · exact pchRange270 i (by omega) h84121
  by_cases h84621 : i < 84621
  · exact pchRange271 i (by omega) h84621
  exact pchRange272 i (by omega) (by omega)

end Ant
