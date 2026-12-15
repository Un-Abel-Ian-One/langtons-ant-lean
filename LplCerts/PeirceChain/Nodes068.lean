import LplCerts.PeirceChain.Data

/-! Node checks 169208–175207 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange448 : ∀ i, 169208 ≤ i → i < 169708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 169208 500 = true)

theorem pchRange449 : ∀ i, 169708 ≤ i → i < 170208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 169708 500 = true)

theorem pchRange450 : ∀ i, 170208 ≤ i → i < 170708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 170208 500 = true)

theorem pchRange451 : ∀ i, 170708 ≤ i → i < 171208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 170708 500 = true)

theorem pchRange452 : ∀ i, 171208 ≤ i → i < 171708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 171208 500 = true)

theorem pchRange453 : ∀ i, 171708 ≤ i → i < 172208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 171708 500 = true)

theorem pchRange454 : ∀ i, 172208 ≤ i → i < 172708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 172208 500 = true)

theorem pchRange455 : ∀ i, 172708 ≤ i → i < 173208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 172708 500 = true)

theorem pchRange456 : ∀ i, 173208 ≤ i → i < 173708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 173208 500 = true)

theorem pchRange457 : ∀ i, 173708 ≤ i → i < 174208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 173708 500 = true)

theorem pchRange458 : ∀ i, 174208 ≤ i → i < 174708 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 174208 500 = true)

theorem pchRange459 : ∀ i, 174708 ≤ i → i < 175208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 174708 500 = true)

theorem pchSpan68 : ∀ i, 169208 ≤ i → i < 175208 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h169708 : i < 169708
  · exact pchRange448 i (by omega) h169708
  by_cases h170208 : i < 170208
  · exact pchRange449 i (by omega) h170208
  by_cases h170708 : i < 170708
  · exact pchRange450 i (by omega) h170708
  by_cases h171208 : i < 171208
  · exact pchRange451 i (by omega) h171208
  by_cases h171708 : i < 171708
  · exact pchRange452 i (by omega) h171708
  by_cases h172208 : i < 172208
  · exact pchRange453 i (by omega) h172208
  by_cases h172708 : i < 172708
  · exact pchRange454 i (by omega) h172708
  by_cases h173208 : i < 173208
  · exact pchRange455 i (by omega) h173208
  by_cases h173708 : i < 173708
  · exact pchRange456 i (by omega) h173708
  by_cases h174208 : i < 174208
  · exact pchRange457 i (by omega) h174208
  by_cases h174708 : i < 174708
  · exact pchRange458 i (by omega) h174708
  exact pchRange459 i (by omega) (by omega)

end Ant
