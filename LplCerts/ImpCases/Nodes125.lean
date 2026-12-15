import LplCerts.ImpCases.Data

/-! Node checks 242996–246995 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange764 : ∀ i, 242996 ≤ i → i < 243496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 242996 500 = true)

theorem icsRange765 : ∀ i, 243496 ≤ i → i < 243996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 243496 500 = true)

theorem icsRange766 : ∀ i, 243996 ≤ i → i < 244496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 243996 500 = true)

theorem icsRange767 : ∀ i, 244496 ≤ i → i < 244996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 244496 500 = true)

theorem icsRange768 : ∀ i, 244996 ≤ i → i < 245496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 244996 500 = true)

theorem icsRange769 : ∀ i, 245496 ≤ i → i < 245996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 245496 500 = true)

theorem icsRange770 : ∀ i, 245996 ≤ i → i < 246496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 245996 500 = true)

theorem icsRange771 : ∀ i, 246496 ≤ i → i < 246996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 246496 500 = true)

theorem icsSpan125 : ∀ i, 242996 ≤ i → i < 246996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h243496 : i < 243496
  · exact icsRange764 i (by omega) h243496
  by_cases h243996 : i < 243996
  · exact icsRange765 i (by omega) h243996
  by_cases h244496 : i < 244496
  · exact icsRange766 i (by omega) h244496
  by_cases h244996 : i < 244996
  · exact icsRange767 i (by omega) h244996
  by_cases h245496 : i < 245496
  · exact icsRange768 i (by omega) h245496
  by_cases h245996 : i < 245996
  · exact icsRange769 i (by omega) h245996
  by_cases h246496 : i < 246496
  · exact icsRange770 i (by omega) h246496
  exact icsRange771 i (by omega) (by omega)

end Ant
