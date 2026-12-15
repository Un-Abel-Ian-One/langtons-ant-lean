import LplCerts.ImpCases.Data

/-! Node checks 10151–10513 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange115 : ∀ i, 10151 ≤ i → i < 10268 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10151 117 = true)

theorem icsRange116 : ∀ i, 10268 ≤ i → i < 10302 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10268 34 = true)

theorem icsRange117 : ∀ i, 10302 ≤ i → i < 10364 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10302 62 = true)

theorem icsRange118 : ∀ i, 10364 ≤ i → i < 10400 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10364 36 = true)

theorem icsRange119 : ∀ i, 10400 ≤ i → i < 10514 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10400 114 = true)

theorem icsSpan23 : ∀ i, 10151 ≤ i → i < 10514 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h10268 : i < 10268
  · exact icsRange115 i (by omega) h10268
  by_cases h10302 : i < 10302
  · exact icsRange116 i (by omega) h10302
  by_cases h10364 : i < 10364
  · exact icsRange117 i (by omega) h10364
  by_cases h10400 : i < 10400
  · exact icsRange118 i (by omega) h10400
  exact icsRange119 i (by omega) (by omega)

end Ant
