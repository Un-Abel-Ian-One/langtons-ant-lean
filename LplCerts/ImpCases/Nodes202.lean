import LplCerts.ImpCases.Data

/-! Node checks 548234–551733 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1406 : ∀ i, 548234 ≤ i → i < 548734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 548234 500 = true)

theorem icsRange1407 : ∀ i, 548734 ≤ i → i < 549234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 548734 500 = true)

theorem icsRange1408 : ∀ i, 549234 ≤ i → i < 549734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 549234 500 = true)

theorem icsRange1409 : ∀ i, 549734 ≤ i → i < 550234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 549734 500 = true)

theorem icsRange1410 : ∀ i, 550234 ≤ i → i < 550734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 550234 500 = true)

theorem icsRange1411 : ∀ i, 550734 ≤ i → i < 551234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 550734 500 = true)

theorem icsRange1412 : ∀ i, 551234 ≤ i → i < 551734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 551234 500 = true)

theorem icsSpan202 : ∀ i, 548234 ≤ i → i < 551734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h548734 : i < 548734
  · exact icsRange1406 i (by omega) h548734
  by_cases h549234 : i < 549234
  · exact icsRange1407 i (by omega) h549234
  by_cases h549734 : i < 549734
  · exact icsRange1408 i (by omega) h549734
  by_cases h550234 : i < 550234
  · exact icsRange1409 i (by omega) h550234
  by_cases h550734 : i < 550734
  · exact icsRange1410 i (by omega) h550734
  by_cases h551234 : i < 551234
  · exact icsRange1411 i (by omega) h551234
  exact icsRange1412 i (by omega) (by omega)

end Ant
