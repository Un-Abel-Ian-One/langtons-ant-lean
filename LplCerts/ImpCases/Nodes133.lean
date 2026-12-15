import LplCerts.ImpCases.Data

/-! Node checks 271131–275630 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange826 : ∀ i, 271131 ≤ i → i < 271631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 271131 500 = true)

theorem icsRange827 : ∀ i, 271631 ≤ i → i < 272131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 271631 500 = true)

theorem icsRange828 : ∀ i, 272131 ≤ i → i < 272631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 272131 500 = true)

theorem icsRange829 : ∀ i, 272631 ≤ i → i < 273131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 272631 500 = true)

theorem icsRange830 : ∀ i, 273131 ≤ i → i < 273631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 273131 500 = true)

theorem icsRange831 : ∀ i, 273631 ≤ i → i < 274131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 273631 500 = true)

theorem icsRange832 : ∀ i, 274131 ≤ i → i < 274631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 274131 500 = true)

theorem icsRange833 : ∀ i, 274631 ≤ i → i < 275131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 274631 500 = true)

theorem icsRange834 : ∀ i, 275131 ≤ i → i < 275631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 275131 500 = true)

theorem icsSpan133 : ∀ i, 271131 ≤ i → i < 275631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h271631 : i < 271631
  · exact icsRange826 i (by omega) h271631
  by_cases h272131 : i < 272131
  · exact icsRange827 i (by omega) h272131
  by_cases h272631 : i < 272631
  · exact icsRange828 i (by omega) h272631
  by_cases h273131 : i < 273131
  · exact icsRange829 i (by omega) h273131
  by_cases h273631 : i < 273631
  · exact icsRange830 i (by omega) h273631
  by_cases h274131 : i < 274131
  · exact icsRange831 i (by omega) h274131
  by_cases h274631 : i < 274631
  · exact icsRange832 i (by omega) h274631
  by_cases h275131 : i < 275131
  · exact icsRange833 i (by omega) h275131
  exact icsRange834 i (by omega) (by omega)

end Ant
