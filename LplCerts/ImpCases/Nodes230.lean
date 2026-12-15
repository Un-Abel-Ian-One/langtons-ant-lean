import LplCerts.ImpCases.Data

/-! Node checks 661006–664309 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1641 : ∀ i, 661006 ≤ i → i < 661506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 661006 500 = true)

theorem icsRange1642 : ∀ i, 661506 ≤ i → i < 662006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 661506 500 = true)

theorem icsRange1643 : ∀ i, 662006 ≤ i → i < 662506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 662006 500 = true)

theorem icsRange1644 : ∀ i, 662506 ≤ i → i < 663006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 662506 500 = true)

theorem icsRange1645 : ∀ i, 663006 ≤ i → i < 663506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 663006 500 = true)

theorem icsRange1646 : ∀ i, 663506 ≤ i → i < 664006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 663506 500 = true)

theorem icsRange1647 : ∀ i, 664006 ≤ i → i < 664310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 664006 304 = true)

theorem icsSpan230 : ∀ i, 661006 ≤ i → i < 664310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h661506 : i < 661506
  · exact icsRange1641 i (by omega) h661506
  by_cases h662006 : i < 662006
  · exact icsRange1642 i (by omega) h662006
  by_cases h662506 : i < 662506
  · exact icsRange1643 i (by omega) h662506
  by_cases h663006 : i < 663006
  · exact icsRange1644 i (by omega) h663006
  by_cases h663506 : i < 663506
  · exact icsRange1645 i (by omega) h663506
  by_cases h664006 : i < 664006
  · exact icsRange1646 i (by omega) h664006
  exact icsRange1647 i (by omega) (by omega)

end Ant
