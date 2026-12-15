import LplCerts.ImpCases.Data

/-! Node checks 166579–170627 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange588 : ∀ i, 166579 ≤ i → i < 166591 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166579 12 = true)

theorem icsRange589 : ∀ i, 166591 ≤ i → i < 166628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166591 37 = true)

theorem icsRange590 : ∀ i, 166628 ≤ i → i < 167128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166628 500 = true)

theorem icsRange591 : ∀ i, 167128 ≤ i → i < 167628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 167128 500 = true)

theorem icsRange592 : ∀ i, 167628 ≤ i → i < 168128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 167628 500 = true)

theorem icsRange593 : ∀ i, 168128 ≤ i → i < 168628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 168128 500 = true)

theorem icsRange594 : ∀ i, 168628 ≤ i → i < 169128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 168628 500 = true)

theorem icsRange595 : ∀ i, 169128 ≤ i → i < 169628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 169128 500 = true)

theorem icsRange596 : ∀ i, 169628 ≤ i → i < 170128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 169628 500 = true)

theorem icsRange597 : ∀ i, 170128 ≤ i → i < 170628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 170128 500 = true)

theorem icsSpan102 : ∀ i, 166579 ≤ i → i < 170628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h166591 : i < 166591
  · exact icsRange588 i (by omega) h166591
  by_cases h166628 : i < 166628
  · exact icsRange589 i (by omega) h166628
  by_cases h167128 : i < 167128
  · exact icsRange590 i (by omega) h167128
  by_cases h167628 : i < 167628
  · exact icsRange591 i (by omega) h167628
  by_cases h168128 : i < 168128
  · exact icsRange592 i (by omega) h168128
  by_cases h168628 : i < 168628
  · exact icsRange593 i (by omega) h168628
  by_cases h169128 : i < 169128
  · exact icsRange594 i (by omega) h169128
  by_cases h169628 : i < 169628
  · exact icsRange595 i (by omega) h169628
  by_cases h170128 : i < 170128
  · exact icsRange596 i (by omega) h170128
  exact icsRange597 i (by omega) (by omega)

end Ant
