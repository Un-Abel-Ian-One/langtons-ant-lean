import LplCerts.PeirceChain.Data

/-! Node checks 273359–277358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange657 : ∀ i, 273359 ≤ i → i < 273859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 273359 500 = true)

theorem pchRange658 : ∀ i, 273859 ≤ i → i < 274359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 273859 500 = true)

theorem pchRange659 : ∀ i, 274359 ≤ i → i < 274859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 274359 500 = true)

theorem pchRange660 : ∀ i, 274859 ≤ i → i < 275359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 274859 500 = true)

theorem pchRange661 : ∀ i, 275359 ≤ i → i < 275859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 275359 500 = true)

theorem pchRange662 : ∀ i, 275859 ≤ i → i < 276359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 275859 500 = true)

theorem pchRange663 : ∀ i, 276359 ≤ i → i < 276859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 276359 500 = true)

theorem pchRange664 : ∀ i, 276859 ≤ i → i < 277359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 276859 500 = true)

theorem pchSpan91 : ∀ i, 273359 ≤ i → i < 277359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h273859 : i < 273859
  · exact pchRange657 i (by omega) h273859
  by_cases h274359 : i < 274359
  · exact pchRange658 i (by omega) h274359
  by_cases h274859 : i < 274859
  · exact pchRange659 i (by omega) h274859
  by_cases h275359 : i < 275359
  · exact pchRange660 i (by omega) h275359
  by_cases h275859 : i < 275859
  · exact pchRange661 i (by omega) h275859
  by_cases h276359 : i < 276359
  · exact pchRange662 i (by omega) h276359
  by_cases h276859 : i < 276859
  · exact pchRange663 i (by omega) h276859
  exact pchRange664 i (by omega) (by omega)

end Ant
