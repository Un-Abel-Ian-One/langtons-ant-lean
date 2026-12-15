import LplCerts.ImpCases.Data

/-! Node checks 503725–509224 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1316 : ∀ i, 503725 ≤ i → i < 504225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 503725 500 = true)

theorem icsRange1317 : ∀ i, 504225 ≤ i → i < 504725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 504225 500 = true)

theorem icsRange1318 : ∀ i, 504725 ≤ i → i < 505225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 504725 500 = true)

theorem icsRange1319 : ∀ i, 505225 ≤ i → i < 505725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 505225 500 = true)

theorem icsRange1320 : ∀ i, 505725 ≤ i → i < 506225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 505725 500 = true)

theorem icsRange1321 : ∀ i, 506225 ≤ i → i < 506725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 506225 500 = true)

theorem icsRange1322 : ∀ i, 506725 ≤ i → i < 507225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 506725 500 = true)

theorem icsRange1323 : ∀ i, 507225 ≤ i → i < 507725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 507225 500 = true)

theorem icsRange1324 : ∀ i, 507725 ≤ i → i < 508225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 507725 500 = true)

theorem icsRange1325 : ∀ i, 508225 ≤ i → i < 508725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 508225 500 = true)

theorem icsRange1326 : ∀ i, 508725 ≤ i → i < 509225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 508725 500 = true)

theorem icsSpan192 : ∀ i, 503725 ≤ i → i < 509225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h504225 : i < 504225
  · exact icsRange1316 i (by omega) h504225
  by_cases h504725 : i < 504725
  · exact icsRange1317 i (by omega) h504725
  by_cases h505225 : i < 505225
  · exact icsRange1318 i (by omega) h505225
  by_cases h505725 : i < 505725
  · exact icsRange1319 i (by omega) h505725
  by_cases h506225 : i < 506225
  · exact icsRange1320 i (by omega) h506225
  by_cases h506725 : i < 506725
  · exact icsRange1321 i (by omega) h506725
  by_cases h507225 : i < 507225
  · exact icsRange1322 i (by omega) h507225
  by_cases h507725 : i < 507725
  · exact icsRange1323 i (by omega) h507725
  by_cases h508225 : i < 508225
  · exact icsRange1324 i (by omega) h508225
  by_cases h508725 : i < 508725
  · exact icsRange1325 i (by omega) h508725
  exact icsRange1326 i (by omega) (by omega)

end Ant
