import LplCerts.ImpCases.Data

/-! Node checks 201934–205433 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange669 : ∀ i, 201934 ≤ i → i < 202434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 201934 500 = true)

theorem icsRange670 : ∀ i, 202434 ≤ i → i < 202934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 202434 500 = true)

theorem icsRange671 : ∀ i, 202934 ≤ i → i < 203434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 202934 500 = true)

theorem icsRange672 : ∀ i, 203434 ≤ i → i < 203934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 203434 500 = true)

theorem icsRange673 : ∀ i, 203934 ≤ i → i < 204434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 203934 500 = true)

theorem icsRange674 : ∀ i, 204434 ≤ i → i < 204934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 204434 500 = true)

theorem icsRange675 : ∀ i, 204934 ≤ i → i < 205434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 204934 500 = true)

theorem icsSpan112 : ∀ i, 201934 ≤ i → i < 205434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h202434 : i < 202434
  · exact icsRange669 i (by omega) h202434
  by_cases h202934 : i < 202934
  · exact icsRange670 i (by omega) h202934
  by_cases h203434 : i < 203434
  · exact icsRange671 i (by omega) h203434
  by_cases h203934 : i < 203934
  · exact icsRange672 i (by omega) h203934
  by_cases h204434 : i < 204434
  · exact icsRange673 i (by omega) h204434
  by_cases h204934 : i < 204934
  · exact icsRange674 i (by omega) h204934
  exact icsRange675 i (by omega) (by omega)

end Ant
