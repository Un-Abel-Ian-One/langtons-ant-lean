import LplCerts.ImpCases.Data

/-! Node checks 127314–130948 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange495 : ∀ i, 127314 ≤ i → i < 127344 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127314 30 = true)

theorem icsRange496 : ∀ i, 127344 ≤ i → i < 127449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127344 105 = true)

theorem icsRange497 : ∀ i, 127449 ≤ i → i < 127949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127449 500 = true)

theorem icsRange498 : ∀ i, 127949 ≤ i → i < 128449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127949 500 = true)

theorem icsRange499 : ∀ i, 128449 ≤ i → i < 128949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 128449 500 = true)

theorem icsRange500 : ∀ i, 128949 ≤ i → i < 129449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 128949 500 = true)

theorem icsRange501 : ∀ i, 129449 ≤ i → i < 129949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 129449 500 = true)

theorem icsRange502 : ∀ i, 129949 ≤ i → i < 130449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 129949 500 = true)

theorem icsRange503 : ∀ i, 130449 ≤ i → i < 130949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 130449 500 = true)

theorem icsSpan89 : ∀ i, 127314 ≤ i → i < 130949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h127344 : i < 127344
  · exact icsRange495 i (by omega) h127344
  by_cases h127449 : i < 127449
  · exact icsRange496 i (by omega) h127449
  by_cases h127949 : i < 127949
  · exact icsRange497 i (by omega) h127949
  by_cases h128449 : i < 128449
  · exact icsRange498 i (by omega) h128449
  by_cases h128949 : i < 128949
  · exact icsRange499 i (by omega) h128949
  by_cases h129449 : i < 129449
  · exact icsRange500 i (by omega) h129449
  by_cases h129949 : i < 129949
  · exact icsRange501 i (by omega) h129949
  by_cases h130449 : i < 130449
  · exact icsRange502 i (by omega) h130449
  exact icsRange503 i (by omega) (by omega)

end Ant
