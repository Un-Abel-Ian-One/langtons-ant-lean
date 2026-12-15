import LplCerts.ImpCases.Data

/-! Node checks 676617–679616 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1673 : ∀ i, 676617 ≤ i → i < 677117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 676617 500 = true)

theorem icsRange1674 : ∀ i, 677117 ≤ i → i < 677617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 677117 500 = true)

theorem icsRange1675 : ∀ i, 677617 ≤ i → i < 678117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 677617 500 = true)

theorem icsRange1676 : ∀ i, 678117 ≤ i → i < 678617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 678117 500 = true)

theorem icsRange1677 : ∀ i, 678617 ≤ i → i < 679117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 678617 500 = true)

theorem icsRange1678 : ∀ i, 679117 ≤ i → i < 679617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 679117 500 = true)

theorem icsSpan234 : ∀ i, 676617 ≤ i → i < 679617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h677117 : i < 677117
  · exact icsRange1673 i (by omega) h677117
  by_cases h677617 : i < 677617
  · exact icsRange1674 i (by omega) h677617
  by_cases h678117 : i < 678117
  · exact icsRange1675 i (by omega) h678117
  by_cases h678617 : i < 678617
  · exact icsRange1676 i (by omega) h678617
  by_cases h679117 : i < 679117
  · exact icsRange1677 i (by omega) h679117
  exact icsRange1678 i (by omega) (by omega)

end Ant
