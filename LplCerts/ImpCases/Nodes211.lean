import LplCerts.ImpCases.Data

/-! Node checks 586036–590035 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1483 : ∀ i, 586036 ≤ i → i < 586536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 586036 500 = true)

theorem icsRange1484 : ∀ i, 586536 ≤ i → i < 587036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 586536 500 = true)

theorem icsRange1485 : ∀ i, 587036 ≤ i → i < 587536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 587036 500 = true)

theorem icsRange1486 : ∀ i, 587536 ≤ i → i < 588036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 587536 500 = true)

theorem icsRange1487 : ∀ i, 588036 ≤ i → i < 588536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 588036 500 = true)

theorem icsRange1488 : ∀ i, 588536 ≤ i → i < 589036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 588536 500 = true)

theorem icsRange1489 : ∀ i, 589036 ≤ i → i < 589536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 589036 500 = true)

theorem icsRange1490 : ∀ i, 589536 ≤ i → i < 590036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 589536 500 = true)

theorem icsSpan211 : ∀ i, 586036 ≤ i → i < 590036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h586536 : i < 586536
  · exact icsRange1483 i (by omega) h586536
  by_cases h587036 : i < 587036
  · exact icsRange1484 i (by omega) h587036
  by_cases h587536 : i < 587536
  · exact icsRange1485 i (by omega) h587536
  by_cases h588036 : i < 588036
  · exact icsRange1486 i (by omega) h588036
  by_cases h588536 : i < 588536
  · exact icsRange1487 i (by omega) h588536
  by_cases h589036 : i < 589036
  · exact icsRange1488 i (by omega) h589036
  by_cases h589536 : i < 589536
  · exact icsRange1489 i (by omega) h589536
  exact icsRange1490 i (by omega) (by omega)

end Ant
