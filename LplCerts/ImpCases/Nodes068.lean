import LplCerts.ImpCases.Data

/-! Node checks 74971–78451 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange361 : ∀ i, 74971 ≤ i → i < 75471 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 74971 500 = true)

theorem icsRange362 : ∀ i, 75471 ≤ i → i < 75971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 75471 500 = true)

theorem icsRange363 : ∀ i, 75971 ≤ i → i < 76452 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 75971 481 = true)

theorem icsRange364 : ∀ i, 76452 ≤ i → i < 76952 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 76452 500 = true)

theorem icsRange365 : ∀ i, 76952 ≤ i → i < 77452 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 76952 500 = true)

theorem icsRange366 : ∀ i, 77452 ≤ i → i < 77952 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 77452 500 = true)

theorem icsRange367 : ∀ i, 77952 ≤ i → i < 78452 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 77952 500 = true)

theorem icsSpan68 : ∀ i, 74971 ≤ i → i < 78452 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h75471 : i < 75471
  · exact icsRange361 i (by omega) h75471
  by_cases h75971 : i < 75971
  · exact icsRange362 i (by omega) h75971
  by_cases h76452 : i < 76452
  · exact icsRange363 i (by omega) h76452
  by_cases h76952 : i < 76952
  · exact icsRange364 i (by omega) h76952
  by_cases h77452 : i < 77452
  · exact icsRange365 i (by omega) h77452
  by_cases h77952 : i < 77952
  · exact icsRange366 i (by omega) h77952
  exact icsRange367 i (by omega) (by omega)

end Ant
