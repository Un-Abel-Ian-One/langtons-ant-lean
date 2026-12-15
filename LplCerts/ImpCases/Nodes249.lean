import LplCerts.ImpCases.Data

/-! Node checks 737260–741259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1796 : ∀ i, 737260 ≤ i → i < 737760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 737260 500 = true)

theorem icsRange1797 : ∀ i, 737760 ≤ i → i < 738260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 737760 500 = true)

theorem icsRange1798 : ∀ i, 738260 ≤ i → i < 738760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 738260 500 = true)

theorem icsRange1799 : ∀ i, 738760 ≤ i → i < 739260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 738760 500 = true)

theorem icsRange1800 : ∀ i, 739260 ≤ i → i < 739760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 739260 500 = true)

theorem icsRange1801 : ∀ i, 739760 ≤ i → i < 740260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 739760 500 = true)

theorem icsRange1802 : ∀ i, 740260 ≤ i → i < 740760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 740260 500 = true)

theorem icsRange1803 : ∀ i, 740760 ≤ i → i < 741260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 740760 500 = true)

theorem icsSpan249 : ∀ i, 737260 ≤ i → i < 741260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h737760 : i < 737760
  · exact icsRange1796 i (by omega) h737760
  by_cases h738260 : i < 738260
  · exact icsRange1797 i (by omega) h738260
  by_cases h738760 : i < 738760
  · exact icsRange1798 i (by omega) h738760
  by_cases h739260 : i < 739260
  · exact icsRange1799 i (by omega) h739260
  by_cases h739760 : i < 739760
  · exact icsRange1800 i (by omega) h739760
  by_cases h740260 : i < 740260
  · exact icsRange1801 i (by omega) h740260
  by_cases h740760 : i < 740760
  · exact icsRange1802 i (by omega) h740760
  exact icsRange1803 i (by omega) (by omega)

end Ant
