import LplCerts.ImpCases.Data

/-! Node checks 157339–161838 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange567 : ∀ i, 157339 ≤ i → i < 157839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 157339 500 = true)

theorem icsRange568 : ∀ i, 157839 ≤ i → i < 158339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 157839 500 = true)

theorem icsRange569 : ∀ i, 158339 ≤ i → i < 158839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 158339 500 = true)

theorem icsRange570 : ∀ i, 158839 ≤ i → i < 159339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 158839 500 = true)

theorem icsRange571 : ∀ i, 159339 ≤ i → i < 159839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 159339 500 = true)

theorem icsRange572 : ∀ i, 159839 ≤ i → i < 160339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 159839 500 = true)

theorem icsRange573 : ∀ i, 160339 ≤ i → i < 160839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 160339 500 = true)

theorem icsRange574 : ∀ i, 160839 ≤ i → i < 161339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 160839 500 = true)

theorem icsRange575 : ∀ i, 161339 ≤ i → i < 161839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 161339 500 = true)

theorem icsSpan99 : ∀ i, 157339 ≤ i → i < 161839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h157839 : i < 157839
  · exact icsRange567 i (by omega) h157839
  by_cases h158339 : i < 158339
  · exact icsRange568 i (by omega) h158339
  by_cases h158839 : i < 158839
  · exact icsRange569 i (by omega) h158839
  by_cases h159339 : i < 159339
  · exact icsRange570 i (by omega) h159339
  by_cases h159839 : i < 159839
  · exact icsRange571 i (by omega) h159839
  by_cases h160339 : i < 160339
  · exact icsRange572 i (by omega) h160339
  by_cases h160839 : i < 160839
  · exact icsRange573 i (by omega) h160839
  by_cases h161339 : i < 161339
  · exact icsRange574 i (by omega) h161339
  exact icsRange575 i (by omega) (by omega)

end Ant
