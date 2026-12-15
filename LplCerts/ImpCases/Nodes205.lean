import LplCerts.ImpCases.Data

/-! Node checks 561234–565633 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1432 : ∀ i, 561234 ≤ i → i < 561734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 561234 500 = true)

theorem icsRange1433 : ∀ i, 561734 ≤ i → i < 562234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 561734 500 = true)

theorem icsRange1434 : ∀ i, 562234 ≤ i → i < 562734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 562234 500 = true)

theorem icsRange1435 : ∀ i, 562734 ≤ i → i < 563134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 562734 400 = true)

theorem icsRange1436 : ∀ i, 563134 ≤ i → i < 563634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 563134 500 = true)

theorem icsRange1437 : ∀ i, 563634 ≤ i → i < 564134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 563634 500 = true)

theorem icsRange1438 : ∀ i, 564134 ≤ i → i < 564634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 564134 500 = true)

theorem icsRange1439 : ∀ i, 564634 ≤ i → i < 565134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 564634 500 = true)

theorem icsRange1440 : ∀ i, 565134 ≤ i → i < 565634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 565134 500 = true)

theorem icsSpan205 : ∀ i, 561234 ≤ i → i < 565634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h561734 : i < 561734
  · exact icsRange1432 i (by omega) h561734
  by_cases h562234 : i < 562234
  · exact icsRange1433 i (by omega) h562234
  by_cases h562734 : i < 562734
  · exact icsRange1434 i (by omega) h562734
  by_cases h563134 : i < 563134
  · exact icsRange1435 i (by omega) h563134
  by_cases h563634 : i < 563634
  · exact icsRange1436 i (by omega) h563634
  by_cases h564134 : i < 564134
  · exact icsRange1437 i (by omega) h564134
  by_cases h564634 : i < 564634
  · exact icsRange1438 i (by omega) h564634
  by_cases h565134 : i < 565134
  · exact icsRange1439 i (by omega) h565134
  exact icsRange1440 i (by omega) (by omega)

end Ant
