import LplCerts.ImpCases.Data

/-! Node checks 750260–754259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1822 : ∀ i, 750260 ≤ i → i < 750760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 750260 500 = true)

theorem icsRange1823 : ∀ i, 750760 ≤ i → i < 751260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 750760 500 = true)

theorem icsRange1824 : ∀ i, 751260 ≤ i → i < 751760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 751260 500 = true)

theorem icsRange1825 : ∀ i, 751760 ≤ i → i < 752260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 751760 500 = true)

theorem icsRange1826 : ∀ i, 752260 ≤ i → i < 752760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 752260 500 = true)

theorem icsRange1827 : ∀ i, 752760 ≤ i → i < 753260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 752760 500 = true)

theorem icsRange1828 : ∀ i, 753260 ≤ i → i < 753760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 753260 500 = true)

theorem icsRange1829 : ∀ i, 753760 ≤ i → i < 754260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 753760 500 = true)

theorem icsSpan252 : ∀ i, 750260 ≤ i → i < 754260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h750760 : i < 750760
  · exact icsRange1822 i (by omega) h750760
  by_cases h751260 : i < 751260
  · exact icsRange1823 i (by omega) h751260
  by_cases h751760 : i < 751760
  · exact icsRange1824 i (by omega) h751760
  by_cases h752260 : i < 752260
  · exact icsRange1825 i (by omega) h752260
  by_cases h752760 : i < 752760
  · exact icsRange1826 i (by omega) h752760
  by_cases h753260 : i < 753260
  · exact icsRange1827 i (by omega) h753260
  by_cases h753760 : i < 753760
  · exact icsRange1828 i (by omega) h753760
  exact icsRange1829 i (by omega) (by omega)

end Ant
