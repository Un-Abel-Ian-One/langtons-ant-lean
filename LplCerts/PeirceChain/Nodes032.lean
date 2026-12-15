import LplCerts.PeirceChain.Data

/-! Node checks 39900–42024 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange166 : ∀ i, 39900 ≤ i → i < 39925 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39900 25 = true)

theorem pchRange167 : ∀ i, 39925 ≤ i → i < 39951 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39925 26 = true)

theorem pchRange168 : ∀ i, 39951 ≤ i → i < 40025 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 39951 74 = true)

theorem pchRange169 : ∀ i, 40025 ≤ i → i < 40525 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 40025 500 = true)

theorem pchRange170 : ∀ i, 40525 ≤ i → i < 41025 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 40525 500 = true)

theorem pchRange171 : ∀ i, 41025 ≤ i → i < 41525 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 41025 500 = true)

theorem pchRange172 : ∀ i, 41525 ≤ i → i < 42025 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 41525 500 = true)

theorem pchSpan32 : ∀ i, 39900 ≤ i → i < 42025 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h39925 : i < 39925
  · exact pchRange166 i (by omega) h39925
  by_cases h39951 : i < 39951
  · exact pchRange167 i (by omega) h39951
  by_cases h40025 : i < 40025
  · exact pchRange168 i (by omega) h40025
  by_cases h40525 : i < 40525
  · exact pchRange169 i (by omega) h40525
  by_cases h41025 : i < 41025
  · exact pchRange170 i (by omega) h41025
  by_cases h41525 : i < 41525
  · exact pchRange171 i (by omega) h41525
  exact pchRange172 i (by omega) (by omega)

end Ant
