import LplCerts.ImpCases.Data

/-! Node checks 103533–106083 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange435 : ∀ i, 103533 ≤ i → i < 103546 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103533 13 = true)

theorem icsRange436 : ∀ i, 103546 ≤ i → i < 103558 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103546 12 = true)

theorem icsRange437 : ∀ i, 103558 ≤ i → i < 103584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103558 26 = true)

theorem icsRange438 : ∀ i, 103584 ≤ i → i < 104084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103584 500 = true)

theorem icsRange439 : ∀ i, 104084 ≤ i → i < 104584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 104084 500 = true)

theorem icsRange440 : ∀ i, 104584 ≤ i → i < 105084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 104584 500 = true)

theorem icsRange441 : ∀ i, 105084 ≤ i → i < 105584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 105084 500 = true)

theorem icsRange442 : ∀ i, 105584 ≤ i → i < 106084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 105584 500 = true)

theorem icsSpan80 : ∀ i, 103533 ≤ i → i < 106084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h103546 : i < 103546
  · exact icsRange435 i (by omega) h103546
  by_cases h103558 : i < 103558
  · exact icsRange436 i (by omega) h103558
  by_cases h103584 : i < 103584
  · exact icsRange437 i (by omega) h103584
  by_cases h104084 : i < 104084
  · exact icsRange438 i (by omega) h104084
  by_cases h104584 : i < 104584
  · exact icsRange439 i (by omega) h104584
  by_cases h105084 : i < 105084
  · exact icsRange440 i (by omega) h105084
  by_cases h105584 : i < 105584
  · exact icsRange441 i (by omega) h105584
  exact icsRange442 i (by omega) (by omega)

end Ant
