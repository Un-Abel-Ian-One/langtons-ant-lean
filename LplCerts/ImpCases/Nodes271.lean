import LplCerts.ImpCases.Data

/-! Node checks 831760–835759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1985 : ∀ i, 831760 ≤ i → i < 832260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 831760 500 = true)

theorem icsRange1986 : ∀ i, 832260 ≤ i → i < 832760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 832260 500 = true)

theorem icsRange1987 : ∀ i, 832760 ≤ i → i < 833260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 832760 500 = true)

theorem icsRange1988 : ∀ i, 833260 ≤ i → i < 833760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 833260 500 = true)

theorem icsRange1989 : ∀ i, 833760 ≤ i → i < 834260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 833760 500 = true)

theorem icsRange1990 : ∀ i, 834260 ≤ i → i < 834760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 834260 500 = true)

theorem icsRange1991 : ∀ i, 834760 ≤ i → i < 835260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 834760 500 = true)

theorem icsRange1992 : ∀ i, 835260 ≤ i → i < 835760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 835260 500 = true)

theorem icsSpan271 : ∀ i, 831760 ≤ i → i < 835760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h832260 : i < 832260
  · exact icsRange1985 i (by omega) h832260
  by_cases h832760 : i < 832760
  · exact icsRange1986 i (by omega) h832760
  by_cases h833260 : i < 833260
  · exact icsRange1987 i (by omega) h833260
  by_cases h833760 : i < 833760
  · exact icsRange1988 i (by omega) h833760
  by_cases h834260 : i < 834260
  · exact icsRange1989 i (by omega) h834260
  by_cases h834760 : i < 834760
  · exact icsRange1990 i (by omega) h834760
  by_cases h835260 : i < 835260
  · exact icsRange1991 i (by omega) h835260
  exact icsRange1992 i (by omega) (by omega)

end Ant
