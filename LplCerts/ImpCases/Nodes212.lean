import LplCerts.ImpCases.Data

/-! Node checks 590036–594035 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1491 : ∀ i, 590036 ≤ i → i < 590536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 590036 500 = true)

theorem icsRange1492 : ∀ i, 590536 ≤ i → i < 591036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 590536 500 = true)

theorem icsRange1493 : ∀ i, 591036 ≤ i → i < 591536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 591036 500 = true)

theorem icsRange1494 : ∀ i, 591536 ≤ i → i < 592036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 591536 500 = true)

theorem icsRange1495 : ∀ i, 592036 ≤ i → i < 592536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 592036 500 = true)

theorem icsRange1496 : ∀ i, 592536 ≤ i → i < 593036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 592536 500 = true)

theorem icsRange1497 : ∀ i, 593036 ≤ i → i < 593536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 593036 500 = true)

theorem icsRange1498 : ∀ i, 593536 ≤ i → i < 594036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 593536 500 = true)

theorem icsSpan212 : ∀ i, 590036 ≤ i → i < 594036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h590536 : i < 590536
  · exact icsRange1491 i (by omega) h590536
  by_cases h591036 : i < 591036
  · exact icsRange1492 i (by omega) h591036
  by_cases h591536 : i < 591536
  · exact icsRange1493 i (by omega) h591536
  by_cases h592036 : i < 592036
  · exact icsRange1494 i (by omega) h592036
  by_cases h592536 : i < 592536
  · exact icsRange1495 i (by omega) h592536
  by_cases h593036 : i < 593036
  · exact icsRange1496 i (by omega) h593036
  by_cases h593536 : i < 593536
  · exact icsRange1497 i (by omega) h593536
  exact icsRange1498 i (by omega) (by omega)

end Ant
