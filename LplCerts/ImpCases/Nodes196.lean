import LplCerts.ImpCases.Data

/-! Node checks 521946–526445 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1353 : ∀ i, 521946 ≤ i → i < 522446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 521946 500 = true)

theorem icsRange1354 : ∀ i, 522446 ≤ i → i < 522946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 522446 500 = true)

theorem icsRange1355 : ∀ i, 522946 ≤ i → i < 523446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 522946 500 = true)

theorem icsRange1356 : ∀ i, 523446 ≤ i → i < 523946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 523446 500 = true)

theorem icsRange1357 : ∀ i, 523946 ≤ i → i < 524446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 523946 500 = true)

theorem icsRange1358 : ∀ i, 524446 ≤ i → i < 524946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 524446 500 = true)

theorem icsRange1359 : ∀ i, 524946 ≤ i → i < 525446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 524946 500 = true)

theorem icsRange1360 : ∀ i, 525446 ≤ i → i < 525946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 525446 500 = true)

theorem icsRange1361 : ∀ i, 525946 ≤ i → i < 526446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 525946 500 = true)

theorem icsSpan196 : ∀ i, 521946 ≤ i → i < 526446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h522446 : i < 522446
  · exact icsRange1353 i (by omega) h522446
  by_cases h522946 : i < 522946
  · exact icsRange1354 i (by omega) h522946
  by_cases h523446 : i < 523446
  · exact icsRange1355 i (by omega) h523446
  by_cases h523946 : i < 523946
  · exact icsRange1356 i (by omega) h523946
  by_cases h524446 : i < 524446
  · exact icsRange1357 i (by omega) h524446
  by_cases h524946 : i < 524946
  · exact icsRange1358 i (by omega) h524946
  by_cases h525446 : i < 525446
  · exact icsRange1359 i (by omega) h525446
  by_cases h525946 : i < 525946
  · exact icsRange1360 i (by omega) h525946
  exact icsRange1361 i (by omega) (by omega)

end Ant
