import LplCerts.PeirceChain.Data

/-! Node checks 2236–2996 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange30 : ∀ i, 2236 ≤ i → i < 2306 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2236 70 = true)

theorem pchRange31 : ∀ i, 2306 ≤ i → i < 2490 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2306 184 = true)

theorem pchRange32 : ∀ i, 2490 ≤ i → i < 2729 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2490 239 = true)

theorem pchRange33 : ∀ i, 2729 ≤ i → i < 2930 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2729 201 = true)

theorem pchRange34 : ∀ i, 2930 ≤ i → i < 2997 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2930 67 = true)

theorem pchSpan6 : ∀ i, 2236 ≤ i → i < 2997 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h2306 : i < 2306
  · exact pchRange30 i (by omega) h2306
  by_cases h2490 : i < 2490
  · exact pchRange31 i (by omega) h2490
  by_cases h2729 : i < 2729
  · exact pchRange32 i (by omega) h2729
  by_cases h2930 : i < 2930
  · exact pchRange33 i (by omega) h2930
  exact pchRange34 i (by omega) (by omega)

end Ant
