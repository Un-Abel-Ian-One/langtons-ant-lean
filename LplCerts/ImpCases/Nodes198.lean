import LplCerts.ImpCases.Data

/-! Node checks 530446–535945 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1370 : ∀ i, 530446 ≤ i → i < 530946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 530446 500 = true)

theorem icsRange1371 : ∀ i, 530946 ≤ i → i < 531446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 530946 500 = true)

theorem icsRange1372 : ∀ i, 531446 ≤ i → i < 531946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 531446 500 = true)

theorem icsRange1373 : ∀ i, 531946 ≤ i → i < 532446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 531946 500 = true)

theorem icsRange1374 : ∀ i, 532446 ≤ i → i < 532946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 532446 500 = true)

theorem icsRange1375 : ∀ i, 532946 ≤ i → i < 533446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 532946 500 = true)

theorem icsRange1376 : ∀ i, 533446 ≤ i → i < 533946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 533446 500 = true)

theorem icsRange1377 : ∀ i, 533946 ≤ i → i < 534446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 533946 500 = true)

theorem icsRange1378 : ∀ i, 534446 ≤ i → i < 534946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 534446 500 = true)

theorem icsRange1379 : ∀ i, 534946 ≤ i → i < 535446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 534946 500 = true)

theorem icsRange1380 : ∀ i, 535446 ≤ i → i < 535946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 535446 500 = true)

theorem icsSpan198 : ∀ i, 530446 ≤ i → i < 535946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h530946 : i < 530946
  · exact icsRange1370 i (by omega) h530946
  by_cases h531446 : i < 531446
  · exact icsRange1371 i (by omega) h531446
  by_cases h531946 : i < 531946
  · exact icsRange1372 i (by omega) h531946
  by_cases h532446 : i < 532446
  · exact icsRange1373 i (by omega) h532446
  by_cases h532946 : i < 532946
  · exact icsRange1374 i (by omega) h532946
  by_cases h533446 : i < 533446
  · exact icsRange1375 i (by omega) h533446
  by_cases h533946 : i < 533946
  · exact icsRange1376 i (by omega) h533946
  by_cases h534446 : i < 534446
  · exact icsRange1377 i (by omega) h534446
  by_cases h534946 : i < 534946
  · exact icsRange1378 i (by omega) h534946
  by_cases h535446 : i < 535446
  · exact icsRange1379 i (by omega) h535446
  exact icsRange1380 i (by omega) (by omega)

end Ant
