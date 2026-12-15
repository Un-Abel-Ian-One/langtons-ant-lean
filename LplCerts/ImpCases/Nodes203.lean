import LplCerts.ImpCases.Data

/-! Node checks 551734–557233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1413 : ∀ i, 551734 ≤ i → i < 552234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 551734 500 = true)

theorem icsRange1414 : ∀ i, 552234 ≤ i → i < 552734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 552234 500 = true)

theorem icsRange1415 : ∀ i, 552734 ≤ i → i < 553234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 552734 500 = true)

theorem icsRange1416 : ∀ i, 553234 ≤ i → i < 553734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 553234 500 = true)

theorem icsRange1417 : ∀ i, 553734 ≤ i → i < 554234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 553734 500 = true)

theorem icsRange1418 : ∀ i, 554234 ≤ i → i < 554734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 554234 500 = true)

theorem icsRange1419 : ∀ i, 554734 ≤ i → i < 555234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 554734 500 = true)

theorem icsRange1420 : ∀ i, 555234 ≤ i → i < 555734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 555234 500 = true)

theorem icsRange1421 : ∀ i, 555734 ≤ i → i < 556234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 555734 500 = true)

theorem icsRange1422 : ∀ i, 556234 ≤ i → i < 556734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 556234 500 = true)

theorem icsRange1423 : ∀ i, 556734 ≤ i → i < 557234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 556734 500 = true)

theorem icsSpan203 : ∀ i, 551734 ≤ i → i < 557234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h552234 : i < 552234
  · exact icsRange1413 i (by omega) h552234
  by_cases h552734 : i < 552734
  · exact icsRange1414 i (by omega) h552734
  by_cases h553234 : i < 553234
  · exact icsRange1415 i (by omega) h553234
  by_cases h553734 : i < 553734
  · exact icsRange1416 i (by omega) h553734
  by_cases h554234 : i < 554234
  · exact icsRange1417 i (by omega) h554234
  by_cases h554734 : i < 554734
  · exact icsRange1418 i (by omega) h554734
  by_cases h555234 : i < 555234
  · exact icsRange1419 i (by omega) h555234
  by_cases h555734 : i < 555734
  · exact icsRange1420 i (by omega) h555734
  by_cases h556234 : i < 556234
  · exact icsRange1421 i (by omega) h556234
  by_cases h556734 : i < 556734
  · exact icsRange1422 i (by omega) h556734
  exact icsRange1423 i (by omega) (by omega)

end Ant
