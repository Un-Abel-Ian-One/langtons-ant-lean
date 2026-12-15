import LplCerts.ImpCases.Data

/-! Node checks 728382–732759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1778 : ∀ i, 728382 ≤ i → i < 728882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 728382 500 = true)

theorem icsRange1779 : ∀ i, 728882 ≤ i → i < 729260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 728882 378 = true)

theorem icsRange1780 : ∀ i, 729260 ≤ i → i < 729760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 729260 500 = true)

theorem icsRange1781 : ∀ i, 729760 ≤ i → i < 730260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 729760 500 = true)

theorem icsRange1782 : ∀ i, 730260 ≤ i → i < 730760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 730260 500 = true)

theorem icsRange1783 : ∀ i, 730760 ≤ i → i < 731260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 730760 500 = true)

theorem icsRange1784 : ∀ i, 731260 ≤ i → i < 731760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 731260 500 = true)

theorem icsRange1785 : ∀ i, 731760 ≤ i → i < 732260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 731760 500 = true)

theorem icsRange1786 : ∀ i, 732260 ≤ i → i < 732760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 732260 500 = true)

theorem icsSpan247 : ∀ i, 728382 ≤ i → i < 732760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h728882 : i < 728882
  · exact icsRange1778 i (by omega) h728882
  by_cases h729260 : i < 729260
  · exact icsRange1779 i (by omega) h729260
  by_cases h729760 : i < 729760
  · exact icsRange1780 i (by omega) h729760
  by_cases h730260 : i < 730260
  · exact icsRange1781 i (by omega) h730260
  by_cases h730760 : i < 730760
  · exact icsRange1782 i (by omega) h730760
  by_cases h731260 : i < 731260
  · exact icsRange1783 i (by omega) h731260
  by_cases h731760 : i < 731760
  · exact icsRange1784 i (by omega) h731760
  by_cases h732260 : i < 732260
  · exact icsRange1785 i (by omega) h732260
  exact icsRange1786 i (by omega) (by omega)

end Ant
