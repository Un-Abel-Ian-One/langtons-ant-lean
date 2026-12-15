import LplCerts.ImpCases.Data

/-! Node checks 10514–10766 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange120 : ∀ i, 10514 ≤ i → i < 10617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10514 103 = true)

theorem icsRange121 : ∀ i, 10617 ≤ i → i < 10666 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10617 49 = true)

theorem icsRange122 : ∀ i, 10666 ≤ i → i < 10685 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10666 19 = true)

theorem icsRange123 : ∀ i, 10685 ≤ i → i < 10737 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10685 52 = true)

theorem icsRange124 : ∀ i, 10737 ≤ i → i < 10767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10737 30 = true)

theorem icsSpan24 : ∀ i, 10514 ≤ i → i < 10767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h10617 : i < 10617
  · exact icsRange120 i (by omega) h10617
  by_cases h10666 : i < 10666
  · exact icsRange121 i (by omega) h10666
  by_cases h10685 : i < 10685
  · exact icsRange122 i (by omega) h10685
  by_cases h10737 : i < 10737
  · exact icsRange123 i (by omega) h10737
  exact icsRange124 i (by omega) (by omega)

end Ant
