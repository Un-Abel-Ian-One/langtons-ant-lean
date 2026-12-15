import LplCerts.ImpCases.Data

/-! Node checks 491320–495724 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1291 : ∀ i, 491320 ≤ i → i < 491781 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 491320 461 = true)

theorem icsRange1292 : ∀ i, 491781 ≤ i → i < 492225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 491781 444 = true)

theorem icsRange1293 : ∀ i, 492225 ≤ i → i < 492725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 492225 500 = true)

theorem icsRange1294 : ∀ i, 492725 ≤ i → i < 493225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 492725 500 = true)

theorem icsRange1295 : ∀ i, 493225 ≤ i → i < 493725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 493225 500 = true)

theorem icsRange1296 : ∀ i, 493725 ≤ i → i < 494225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 493725 500 = true)

theorem icsRange1297 : ∀ i, 494225 ≤ i → i < 494725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 494225 500 = true)

theorem icsRange1298 : ∀ i, 494725 ≤ i → i < 495225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 494725 500 = true)

theorem icsRange1299 : ∀ i, 495225 ≤ i → i < 495725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 495225 500 = true)

theorem icsSpan189 : ∀ i, 491320 ≤ i → i < 495725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h491781 : i < 491781
  · exact icsRange1291 i (by omega) h491781
  by_cases h492225 : i < 492225
  · exact icsRange1292 i (by omega) h492225
  by_cases h492725 : i < 492725
  · exact icsRange1293 i (by omega) h492725
  by_cases h493225 : i < 493225
  · exact icsRange1294 i (by omega) h493225
  by_cases h493725 : i < 493725
  · exact icsRange1295 i (by omega) h493725
  by_cases h494225 : i < 494225
  · exact icsRange1296 i (by omega) h494225
  by_cases h494725 : i < 494725
  · exact icsRange1297 i (by omega) h494725
  by_cases h495225 : i < 495225
  · exact icsRange1298 i (by omega) h495225
  exact icsRange1299 i (by omega) (by omega)

end Ant
