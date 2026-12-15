import LplCerts.ImpCases.Data

/-! Node checks 359214–363713 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1017 : ∀ i, 359214 ≤ i → i < 359714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 359214 500 = true)

theorem icsRange1018 : ∀ i, 359714 ≤ i → i < 360214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 359714 500 = true)

theorem icsRange1019 : ∀ i, 360214 ≤ i → i < 360714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 360214 500 = true)

theorem icsRange1020 : ∀ i, 360714 ≤ i → i < 361214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 360714 500 = true)

theorem icsRange1021 : ∀ i, 361214 ≤ i → i < 361714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 361214 500 = true)

theorem icsRange1022 : ∀ i, 361714 ≤ i → i < 362214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 361714 500 = true)

theorem icsRange1023 : ∀ i, 362214 ≤ i → i < 362714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 362214 500 = true)

theorem icsRange1024 : ∀ i, 362714 ≤ i → i < 363214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 362714 500 = true)

theorem icsRange1025 : ∀ i, 363214 ≤ i → i < 363714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 363214 500 = true)

theorem icsSpan157 : ∀ i, 359214 ≤ i → i < 363714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h359714 : i < 359714
  · exact icsRange1017 i (by omega) h359714
  by_cases h360214 : i < 360214
  · exact icsRange1018 i (by omega) h360214
  by_cases h360714 : i < 360714
  · exact icsRange1019 i (by omega) h360714
  by_cases h361214 : i < 361214
  · exact icsRange1020 i (by omega) h361214
  by_cases h361714 : i < 361714
  · exact icsRange1021 i (by omega) h361714
  by_cases h362214 : i < 362214
  · exact icsRange1022 i (by omega) h362214
  by_cases h362714 : i < 362714
  · exact icsRange1023 i (by omega) h362714
  by_cases h363214 : i < 363214
  · exact icsRange1024 i (by omega) h363214
  exact icsRange1025 i (by omega) (by omega)

end Ant
