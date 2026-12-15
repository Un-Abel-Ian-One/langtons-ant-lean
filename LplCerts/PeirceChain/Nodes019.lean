import LplCerts.PeirceChain.Data

/-! Node checks 15865–18275 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange95 : ∀ i, 15865 ≤ i → i < 16012 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 15865 147 = true)

theorem pchRange96 : ∀ i, 16012 ≤ i → i < 16512 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 16012 500 = true)

theorem pchRange97 : ∀ i, 16512 ≤ i → i < 17000 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 16512 488 = true)

theorem pchRange98 : ∀ i, 17000 ≤ i → i < 17500 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 17000 500 = true)

theorem pchRange99 : ∀ i, 17500 ≤ i → i < 18000 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 17500 500 = true)

theorem pchRange100 : ∀ i, 18000 ≤ i → i < 18276 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 18000 276 = true)

theorem pchSpan19 : ∀ i, 15865 ≤ i → i < 18276 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h16012 : i < 16012
  · exact pchRange95 i (by omega) h16012
  by_cases h16512 : i < 16512
  · exact pchRange96 i (by omega) h16512
  by_cases h17000 : i < 17000
  · exact pchRange97 i (by omega) h17000
  by_cases h17500 : i < 17500
  · exact pchRange98 i (by omega) h17500
  by_cases h18000 : i < 18000
  · exact pchRange99 i (by omega) h18000
  exact pchRange100 i (by omega) (by omega)

end Ant
