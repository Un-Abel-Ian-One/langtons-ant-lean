import LplCerts.ImpCases.Data

/-! Node checks 27286–29799 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange206 : ∀ i, 27286 ≤ i → i < 27300 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27286 14 = true)

theorem icsRange207 : ∀ i, 27300 ≤ i → i < 27800 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27300 500 = true)

theorem icsRange208 : ∀ i, 27800 ≤ i → i < 28300 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27800 500 = true)

theorem icsRange209 : ∀ i, 28300 ≤ i → i < 28800 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 28300 500 = true)

theorem icsRange210 : ∀ i, 28800 ≤ i → i < 29300 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 28800 500 = true)

theorem icsRange211 : ∀ i, 29300 ≤ i → i < 29800 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 29300 500 = true)

theorem icsSpan41 : ∀ i, 27286 ≤ i → i < 29800 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h27300 : i < 27300
  · exact icsRange206 i (by omega) h27300
  by_cases h27800 : i < 27800
  · exact icsRange207 i (by omega) h27800
  by_cases h28300 : i < 28300
  · exact icsRange208 i (by omega) h28300
  by_cases h28800 : i < 28800
  · exact icsRange209 i (by omega) h28800
  by_cases h29300 : i < 29300
  · exact icsRange210 i (by omega) h29300
  exact icsRange211 i (by omega) (by omega)

end Ant
