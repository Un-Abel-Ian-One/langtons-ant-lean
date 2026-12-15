import LplCerts.ImpCases.Data

/-! Node checks 517225–521945 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1343 : ∀ i, 517225 ≤ i → i < 517446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 517225 221 = true)

theorem icsRange1344 : ∀ i, 517446 ≤ i → i < 517946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 517446 500 = true)

theorem icsRange1345 : ∀ i, 517946 ≤ i → i < 518446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 517946 500 = true)

theorem icsRange1346 : ∀ i, 518446 ≤ i → i < 518946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 518446 500 = true)

theorem icsRange1347 : ∀ i, 518946 ≤ i → i < 519446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 518946 500 = true)

theorem icsRange1348 : ∀ i, 519446 ≤ i → i < 519946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 519446 500 = true)

theorem icsRange1349 : ∀ i, 519946 ≤ i → i < 520446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 519946 500 = true)

theorem icsRange1350 : ∀ i, 520446 ≤ i → i < 520946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 520446 500 = true)

theorem icsRange1351 : ∀ i, 520946 ≤ i → i < 521446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 520946 500 = true)

theorem icsRange1352 : ∀ i, 521446 ≤ i → i < 521946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 521446 500 = true)

theorem icsSpan195 : ∀ i, 517225 ≤ i → i < 521946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h517446 : i < 517446
  · exact icsRange1343 i (by omega) h517446
  by_cases h517946 : i < 517946
  · exact icsRange1344 i (by omega) h517946
  by_cases h518446 : i < 518446
  · exact icsRange1345 i (by omega) h518446
  by_cases h518946 : i < 518946
  · exact icsRange1346 i (by omega) h518946
  by_cases h519446 : i < 519446
  · exact icsRange1347 i (by omega) h519446
  by_cases h519946 : i < 519946
  · exact icsRange1348 i (by omega) h519946
  by_cases h520446 : i < 520446
  · exact icsRange1349 i (by omega) h520446
  by_cases h520946 : i < 520946
  · exact icsRange1350 i (by omega) h520946
  by_cases h521446 : i < 521446
  · exact icsRange1351 i (by omega) h521446
  exact icsRange1352 i (by omega) (by omega)

end Ant
