import LplCerts.ImpCases.Data

/-! Node checks 679617–684107 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1679 : ∀ i, 679617 ≤ i → i < 680108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 679617 491 = true)

theorem icsRange1680 : ∀ i, 680108 ≤ i → i < 680608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 680108 500 = true)

theorem icsRange1681 : ∀ i, 680608 ≤ i → i < 681108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 680608 500 = true)

theorem icsRange1682 : ∀ i, 681108 ≤ i → i < 681608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 681108 500 = true)

theorem icsRange1683 : ∀ i, 681608 ≤ i → i < 682108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 681608 500 = true)

theorem icsRange1684 : ∀ i, 682108 ≤ i → i < 682608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 682108 500 = true)

theorem icsRange1685 : ∀ i, 682608 ≤ i → i < 683108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 682608 500 = true)

theorem icsRange1686 : ∀ i, 683108 ≤ i → i < 683608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 683108 500 = true)

theorem icsRange1687 : ∀ i, 683608 ≤ i → i < 684108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 683608 500 = true)

theorem icsSpan235 : ∀ i, 679617 ≤ i → i < 684108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h680108 : i < 680108
  · exact icsRange1679 i (by omega) h680108
  by_cases h680608 : i < 680608
  · exact icsRange1680 i (by omega) h680608
  by_cases h681108 : i < 681108
  · exact icsRange1681 i (by omega) h681108
  by_cases h681608 : i < 681608
  · exact icsRange1682 i (by omega) h681608
  by_cases h682108 : i < 682108
  · exact icsRange1683 i (by omega) h682108
  by_cases h682608 : i < 682608
  · exact icsRange1684 i (by omega) h682608
  by_cases h683108 : i < 683108
  · exact icsRange1685 i (by omega) h683108
  by_cases h683608 : i < 683608
  · exact icsRange1686 i (by omega) h683608
  exact icsRange1687 i (by omega) (by omega)

end Ant
