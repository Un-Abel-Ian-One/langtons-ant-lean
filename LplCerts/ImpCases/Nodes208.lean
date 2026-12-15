import LplCerts.ImpCases.Data

/-! Node checks 573634–578528 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1457 : ∀ i, 573634 ≤ i → i < 574029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 573634 395 = true)

theorem icsRange1458 : ∀ i, 574029 ≤ i → i < 574529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 574029 500 = true)

theorem icsRange1459 : ∀ i, 574529 ≤ i → i < 575029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 574529 500 = true)

theorem icsRange1460 : ∀ i, 575029 ≤ i → i < 575529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 575029 500 = true)

theorem icsRange1461 : ∀ i, 575529 ≤ i → i < 576029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 575529 500 = true)

theorem icsRange1462 : ∀ i, 576029 ≤ i → i < 576529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 576029 500 = true)

theorem icsRange1463 : ∀ i, 576529 ≤ i → i < 577029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 576529 500 = true)

theorem icsRange1464 : ∀ i, 577029 ≤ i → i < 577529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 577029 500 = true)

theorem icsRange1465 : ∀ i, 577529 ≤ i → i < 578029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 577529 500 = true)

theorem icsRange1466 : ∀ i, 578029 ≤ i → i < 578529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 578029 500 = true)

theorem icsSpan208 : ∀ i, 573634 ≤ i → i < 578529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h574029 : i < 574029
  · exact icsRange1457 i (by omega) h574029
  by_cases h574529 : i < 574529
  · exact icsRange1458 i (by omega) h574529
  by_cases h575029 : i < 575029
  · exact icsRange1459 i (by omega) h575029
  by_cases h575529 : i < 575529
  · exact icsRange1460 i (by omega) h575529
  by_cases h576029 : i < 576029
  · exact icsRange1461 i (by omega) h576029
  by_cases h576529 : i < 576529
  · exact icsRange1462 i (by omega) h576529
  by_cases h577029 : i < 577029
  · exact icsRange1463 i (by omega) h577029
  by_cases h577529 : i < 577529
  · exact icsRange1464 i (by omega) h577529
  by_cases h578029 : i < 578029
  · exact icsRange1465 i (by omega) h578029
  exact icsRange1466 i (by omega) (by omega)

end Ant
