import LplCerts.ImpCases.Data

/-! Node checks 788760–793259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1899 : ∀ i, 788760 ≤ i → i < 789260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 788760 500 = true)

theorem icsRange1900 : ∀ i, 789260 ≤ i → i < 789760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 789260 500 = true)

theorem icsRange1901 : ∀ i, 789760 ≤ i → i < 790260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 789760 500 = true)

theorem icsRange1902 : ∀ i, 790260 ≤ i → i < 790760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 790260 500 = true)

theorem icsRange1903 : ∀ i, 790760 ≤ i → i < 791260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 790760 500 = true)

theorem icsRange1904 : ∀ i, 791260 ≤ i → i < 791760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 791260 500 = true)

theorem icsRange1905 : ∀ i, 791760 ≤ i → i < 792260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 791760 500 = true)

theorem icsRange1906 : ∀ i, 792260 ≤ i → i < 792760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 792260 500 = true)

theorem icsRange1907 : ∀ i, 792760 ≤ i → i < 793260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 792760 500 = true)

theorem icsSpan261 : ∀ i, 788760 ≤ i → i < 793260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h789260 : i < 789260
  · exact icsRange1899 i (by omega) h789260
  by_cases h789760 : i < 789760
  · exact icsRange1900 i (by omega) h789760
  by_cases h790260 : i < 790260
  · exact icsRange1901 i (by omega) h790260
  by_cases h790760 : i < 790760
  · exact icsRange1902 i (by omega) h790760
  by_cases h791260 : i < 791260
  · exact icsRange1903 i (by omega) h791260
  by_cases h791760 : i < 791760
  · exact icsRange1904 i (by omega) h791760
  by_cases h792260 : i < 792260
  · exact icsRange1905 i (by omega) h792260
  by_cases h792760 : i < 792760
  · exact icsRange1906 i (by omega) h792760
  exact icsRange1907 i (by omega) (by omega)

end Ant
