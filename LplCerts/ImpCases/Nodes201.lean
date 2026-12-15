import LplCerts.ImpCases.Data

/-! Node checks 544234–548233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1398 : ∀ i, 544234 ≤ i → i < 544734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 544234 500 = true)

theorem icsRange1399 : ∀ i, 544734 ≤ i → i < 545234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 544734 500 = true)

theorem icsRange1400 : ∀ i, 545234 ≤ i → i < 545734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 545234 500 = true)

theorem icsRange1401 : ∀ i, 545734 ≤ i → i < 546234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 545734 500 = true)

theorem icsRange1402 : ∀ i, 546234 ≤ i → i < 546734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 546234 500 = true)

theorem icsRange1403 : ∀ i, 546734 ≤ i → i < 547234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 546734 500 = true)

theorem icsRange1404 : ∀ i, 547234 ≤ i → i < 547734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 547234 500 = true)

theorem icsRange1405 : ∀ i, 547734 ≤ i → i < 548234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 547734 500 = true)

theorem icsSpan201 : ∀ i, 544234 ≤ i → i < 548234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h544734 : i < 544734
  · exact icsRange1398 i (by omega) h544734
  by_cases h545234 : i < 545234
  · exact icsRange1399 i (by omega) h545234
  by_cases h545734 : i < 545734
  · exact icsRange1400 i (by omega) h545734
  by_cases h546234 : i < 546234
  · exact icsRange1401 i (by omega) h546234
  by_cases h546734 : i < 546734
  · exact icsRange1402 i (by omega) h546734
  by_cases h547234 : i < 547234
  · exact icsRange1403 i (by omega) h547234
  by_cases h547734 : i < 547734
  · exact icsRange1404 i (by omega) h547734
  exact icsRange1405 i (by omega) (by omega)

end Ant
