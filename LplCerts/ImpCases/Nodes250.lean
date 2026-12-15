import LplCerts.ImpCases.Data

/-! Node checks 741260–745759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1804 : ∀ i, 741260 ≤ i → i < 741760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 741260 500 = true)

theorem icsRange1805 : ∀ i, 741760 ≤ i → i < 742260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 741760 500 = true)

theorem icsRange1806 : ∀ i, 742260 ≤ i → i < 742760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 742260 500 = true)

theorem icsRange1807 : ∀ i, 742760 ≤ i → i < 743260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 742760 500 = true)

theorem icsRange1808 : ∀ i, 743260 ≤ i → i < 743760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 743260 500 = true)

theorem icsRange1809 : ∀ i, 743760 ≤ i → i < 744260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 743760 500 = true)

theorem icsRange1810 : ∀ i, 744260 ≤ i → i < 744760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 744260 500 = true)

theorem icsRange1811 : ∀ i, 744760 ≤ i → i < 745260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 744760 500 = true)

theorem icsRange1812 : ∀ i, 745260 ≤ i → i < 745760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 745260 500 = true)

theorem icsSpan250 : ∀ i, 741260 ≤ i → i < 745760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h741760 : i < 741760
  · exact icsRange1804 i (by omega) h741760
  by_cases h742260 : i < 742260
  · exact icsRange1805 i (by omega) h742260
  by_cases h742760 : i < 742760
  · exact icsRange1806 i (by omega) h742760
  by_cases h743260 : i < 743260
  · exact icsRange1807 i (by omega) h743260
  by_cases h743760 : i < 743760
  · exact icsRange1808 i (by omega) h743760
  by_cases h744260 : i < 744260
  · exact icsRange1809 i (by omega) h744260
  by_cases h744760 : i < 744760
  · exact icsRange1810 i (by omega) h744760
  by_cases h745260 : i < 745260
  · exact icsRange1811 i (by omega) h745260
  exact icsRange1812 i (by omega) (by omega)

end Ant
