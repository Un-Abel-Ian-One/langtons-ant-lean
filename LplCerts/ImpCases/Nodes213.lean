import LplCerts.ImpCases.Data

/-! Node checks 594036–598662 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1499 : ∀ i, 594036 ≤ i → i < 594163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 594036 127 = true)

theorem icsRange1500 : ∀ i, 594163 ≤ i → i < 594663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 594163 500 = true)

theorem icsRange1501 : ∀ i, 594663 ≤ i → i < 595163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 594663 500 = true)

theorem icsRange1502 : ∀ i, 595163 ≤ i → i < 595663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 595163 500 = true)

theorem icsRange1503 : ∀ i, 595663 ≤ i → i < 596163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 595663 500 = true)

theorem icsRange1504 : ∀ i, 596163 ≤ i → i < 596663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 596163 500 = true)

theorem icsRange1505 : ∀ i, 596663 ≤ i → i < 597163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 596663 500 = true)

theorem icsRange1506 : ∀ i, 597163 ≤ i → i < 597663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 597163 500 = true)

theorem icsRange1507 : ∀ i, 597663 ≤ i → i < 598163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 597663 500 = true)

theorem icsRange1508 : ∀ i, 598163 ≤ i → i < 598663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 598163 500 = true)

theorem icsSpan213 : ∀ i, 594036 ≤ i → i < 598663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h594163 : i < 594163
  · exact icsRange1499 i (by omega) h594163
  by_cases h594663 : i < 594663
  · exact icsRange1500 i (by omega) h594663
  by_cases h595163 : i < 595163
  · exact icsRange1501 i (by omega) h595163
  by_cases h595663 : i < 595663
  · exact icsRange1502 i (by omega) h595663
  by_cases h596163 : i < 596163
  · exact icsRange1503 i (by omega) h596163
  by_cases h596663 : i < 596663
  · exact icsRange1504 i (by omega) h596663
  by_cases h597163 : i < 597163
  · exact icsRange1505 i (by omega) h597163
  by_cases h597663 : i < 597663
  · exact icsRange1506 i (by omega) h597663
  by_cases h598163 : i < 598163
  · exact icsRange1507 i (by omega) h598163
  exact icsRange1508 i (by omega) (by omega)

end Ant
