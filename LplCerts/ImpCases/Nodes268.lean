import LplCerts.ImpCases.Data

/-! Node checks 819260–823759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1960 : ∀ i, 819260 ≤ i → i < 819760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 819260 500 = true)

theorem icsRange1961 : ∀ i, 819760 ≤ i → i < 820260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 819760 500 = true)

theorem icsRange1962 : ∀ i, 820260 ≤ i → i < 820760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 820260 500 = true)

theorem icsRange1963 : ∀ i, 820760 ≤ i → i < 821260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 820760 500 = true)

theorem icsRange1964 : ∀ i, 821260 ≤ i → i < 821760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 821260 500 = true)

theorem icsRange1965 : ∀ i, 821760 ≤ i → i < 822260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 821760 500 = true)

theorem icsRange1966 : ∀ i, 822260 ≤ i → i < 822760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 822260 500 = true)

theorem icsRange1967 : ∀ i, 822760 ≤ i → i < 823260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 822760 500 = true)

theorem icsRange1968 : ∀ i, 823260 ≤ i → i < 823760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 823260 500 = true)

theorem icsSpan268 : ∀ i, 819260 ≤ i → i < 823760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h819760 : i < 819760
  · exact icsRange1960 i (by omega) h819760
  by_cases h820260 : i < 820260
  · exact icsRange1961 i (by omega) h820260
  by_cases h820760 : i < 820760
  · exact icsRange1962 i (by omega) h820760
  by_cases h821260 : i < 821260
  · exact icsRange1963 i (by omega) h821260
  by_cases h821760 : i < 821760
  · exact icsRange1964 i (by omega) h821760
  by_cases h822260 : i < 822260
  · exact icsRange1965 i (by omega) h822260
  by_cases h822760 : i < 822760
  · exact icsRange1966 i (by omega) h822760
  by_cases h823260 : i < 823260
  · exact icsRange1967 i (by omega) h823260
  exact icsRange1968 i (by omega) (by omega)

end Ant
