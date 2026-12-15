import LplCerts.ImpCases.Data

/-! Node checks 598663–602662 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1509 : ∀ i, 598663 ≤ i → i < 599163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 598663 500 = true)

theorem icsRange1510 : ∀ i, 599163 ≤ i → i < 599663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 599163 500 = true)

theorem icsRange1511 : ∀ i, 599663 ≤ i → i < 600163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 599663 500 = true)

theorem icsRange1512 : ∀ i, 600163 ≤ i → i < 600663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 600163 500 = true)

theorem icsRange1513 : ∀ i, 600663 ≤ i → i < 601163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 600663 500 = true)

theorem icsRange1514 : ∀ i, 601163 ≤ i → i < 601663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 601163 500 = true)

theorem icsRange1515 : ∀ i, 601663 ≤ i → i < 602163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 601663 500 = true)

theorem icsRange1516 : ∀ i, 602163 ≤ i → i < 602663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 602163 500 = true)

theorem icsSpan214 : ∀ i, 598663 ≤ i → i < 602663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h599163 : i < 599163
  · exact icsRange1509 i (by omega) h599163
  by_cases h599663 : i < 599663
  · exact icsRange1510 i (by omega) h599663
  by_cases h600163 : i < 600163
  · exact icsRange1511 i (by omega) h600163
  by_cases h600663 : i < 600663
  · exact icsRange1512 i (by omega) h600663
  by_cases h601163 : i < 601163
  · exact icsRange1513 i (by omega) h601163
  by_cases h601663 : i < 601663
  · exact icsRange1514 i (by omega) h601663
  by_cases h602163 : i < 602163
  · exact icsRange1515 i (by omega) h602163
  exact icsRange1516 i (by omega) (by omega)

end Ant
