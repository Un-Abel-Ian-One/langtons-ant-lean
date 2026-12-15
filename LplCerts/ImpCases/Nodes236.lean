import LplCerts.ImpCases.Data

/-! Node checks 684108–687542 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1688 : ∀ i, 684108 ≤ i → i < 684608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 684108 500 = true)

theorem icsRange1689 : ∀ i, 684608 ≤ i → i < 685108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 684608 500 = true)

theorem icsRange1690 : ∀ i, 685108 ≤ i → i < 685608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 685108 500 = true)

theorem icsRange1691 : ∀ i, 685608 ≤ i → i < 686108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 685608 500 = true)

theorem icsRange1692 : ∀ i, 686108 ≤ i → i < 686608 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 686108 500 = true)

theorem icsRange1693 : ∀ i, 686608 ≤ i → i < 687108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 686608 500 = true)

theorem icsRange1694 : ∀ i, 687108 ≤ i → i < 687543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 687108 435 = true)

theorem icsSpan236 : ∀ i, 684108 ≤ i → i < 687543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h684608 : i < 684608
  · exact icsRange1688 i (by omega) h684608
  by_cases h685108 : i < 685108
  · exact icsRange1689 i (by omega) h685108
  by_cases h685608 : i < 685608
  · exact icsRange1690 i (by omega) h685608
  by_cases h686108 : i < 686108
  · exact icsRange1691 i (by omega) h686108
  by_cases h686608 : i < 686608
  · exact icsRange1692 i (by omega) h686608
  by_cases h687108 : i < 687108
  · exact icsRange1693 i (by omega) h687108
  exact icsRange1694 i (by omega) (by omega)

end Ant
