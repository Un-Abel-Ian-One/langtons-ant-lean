import LplCerts.ImpCases.Data

/-! Node checks 570134–573633 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1450 : ∀ i, 570134 ≤ i → i < 570634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 570134 500 = true)

theorem icsRange1451 : ∀ i, 570634 ≤ i → i < 571134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 570634 500 = true)

theorem icsRange1452 : ∀ i, 571134 ≤ i → i < 571634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 571134 500 = true)

theorem icsRange1453 : ∀ i, 571634 ≤ i → i < 572134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 571634 500 = true)

theorem icsRange1454 : ∀ i, 572134 ≤ i → i < 572634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 572134 500 = true)

theorem icsRange1455 : ∀ i, 572634 ≤ i → i < 573134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 572634 500 = true)

theorem icsRange1456 : ∀ i, 573134 ≤ i → i < 573634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 573134 500 = true)

theorem icsSpan207 : ∀ i, 570134 ≤ i → i < 573634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h570634 : i < 570634
  · exact icsRange1450 i (by omega) h570634
  by_cases h571134 : i < 571134
  · exact icsRange1451 i (by omega) h571134
  by_cases h571634 : i < 571634
  · exact icsRange1452 i (by omega) h571634
  by_cases h572134 : i < 572134
  · exact icsRange1453 i (by omega) h572134
  by_cases h572634 : i < 572634
  · exact icsRange1454 i (by omega) h572634
  by_cases h573134 : i < 573134
  · exact icsRange1455 i (by omega) h573134
  exact icsRange1456 i (by omega) (by omega)

end Ant
