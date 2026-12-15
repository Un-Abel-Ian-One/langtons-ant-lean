import LplCerts.PeirceChain.Data

/-! Node checks 184507–188506 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange479 : ∀ i, 184507 ≤ i → i < 185007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 184507 500 = true)

theorem pchRange480 : ∀ i, 185007 ≤ i → i < 185507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 185007 500 = true)

theorem pchRange481 : ∀ i, 185507 ≤ i → i < 186007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 185507 500 = true)

theorem pchRange482 : ∀ i, 186007 ≤ i → i < 186507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 186007 500 = true)

theorem pchRange483 : ∀ i, 186507 ≤ i → i < 187007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 186507 500 = true)

theorem pchRange484 : ∀ i, 187007 ≤ i → i < 187507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 187007 500 = true)

theorem pchRange485 : ∀ i, 187507 ≤ i → i < 188007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 187507 500 = true)

theorem pchRange486 : ∀ i, 188007 ≤ i → i < 188507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 188007 500 = true)

theorem pchSpan71 : ∀ i, 184507 ≤ i → i < 188507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h185007 : i < 185007
  · exact pchRange479 i (by omega) h185007
  by_cases h185507 : i < 185507
  · exact pchRange480 i (by omega) h185507
  by_cases h186007 : i < 186007
  · exact pchRange481 i (by omega) h186007
  by_cases h186507 : i < 186507
  · exact pchRange482 i (by omega) h186507
  by_cases h187007 : i < 187007
  · exact pchRange483 i (by omega) h187007
  by_cases h187507 : i < 187507
  · exact pchRange484 i (by omega) h187507
  by_cases h188007 : i < 188007
  · exact pchRange485 i (by omega) h188007
  exact pchRange486 i (by omega) (by omega)

end Ant
