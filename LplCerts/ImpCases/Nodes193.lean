import LplCerts.ImpCases.Data

/-! Node checks 509225–513724 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1327 : ∀ i, 509225 ≤ i → i < 509725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 509225 500 = true)

theorem icsRange1328 : ∀ i, 509725 ≤ i → i < 510225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 509725 500 = true)

theorem icsRange1329 : ∀ i, 510225 ≤ i → i < 510725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 510225 500 = true)

theorem icsRange1330 : ∀ i, 510725 ≤ i → i < 511225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 510725 500 = true)

theorem icsRange1331 : ∀ i, 511225 ≤ i → i < 511725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 511225 500 = true)

theorem icsRange1332 : ∀ i, 511725 ≤ i → i < 512225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 511725 500 = true)

theorem icsRange1333 : ∀ i, 512225 ≤ i → i < 512725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 512225 500 = true)

theorem icsRange1334 : ∀ i, 512725 ≤ i → i < 513225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 512725 500 = true)

theorem icsRange1335 : ∀ i, 513225 ≤ i → i < 513725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 513225 500 = true)

theorem icsSpan193 : ∀ i, 509225 ≤ i → i < 513725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h509725 : i < 509725
  · exact icsRange1327 i (by omega) h509725
  by_cases h510225 : i < 510225
  · exact icsRange1328 i (by omega) h510225
  by_cases h510725 : i < 510725
  · exact icsRange1329 i (by omega) h510725
  by_cases h511225 : i < 511225
  · exact icsRange1330 i (by omega) h511225
  by_cases h511725 : i < 511725
  · exact icsRange1331 i (by omega) h511725
  by_cases h512225 : i < 512225
  · exact icsRange1332 i (by omega) h512225
  by_cases h512725 : i < 512725
  · exact icsRange1333 i (by omega) h512725
  by_cases h513225 : i < 513225
  · exact icsRange1334 i (by omega) h513225
  exact icsRange1335 i (by omega) (by omega)

end Ant
