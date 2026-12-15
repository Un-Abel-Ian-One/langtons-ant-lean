import LplCerts.ImpCases.Data

/-! Node checks 72408–74970 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange353 : ∀ i, 72408 ≤ i → i < 72422 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72408 14 = true)

theorem icsRange354 : ∀ i, 72422 ≤ i → i < 72457 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72422 35 = true)

theorem icsRange355 : ∀ i, 72457 ≤ i → i < 72471 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72457 14 = true)

theorem icsRange356 : ∀ i, 72471 ≤ i → i < 72971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72471 500 = true)

theorem icsRange357 : ∀ i, 72971 ≤ i → i < 73471 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72971 500 = true)

theorem icsRange358 : ∀ i, 73471 ≤ i → i < 73971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 73471 500 = true)

theorem icsRange359 : ∀ i, 73971 ≤ i → i < 74471 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 73971 500 = true)

theorem icsRange360 : ∀ i, 74471 ≤ i → i < 74971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 74471 500 = true)

theorem icsSpan67 : ∀ i, 72408 ≤ i → i < 74971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h72422 : i < 72422
  · exact icsRange353 i (by omega) h72422
  by_cases h72457 : i < 72457
  · exact icsRange354 i (by omega) h72457
  by_cases h72471 : i < 72471
  · exact icsRange355 i (by omega) h72471
  by_cases h72971 : i < 72971
  · exact icsRange356 i (by omega) h72971
  by_cases h73471 : i < 73471
  · exact icsRange357 i (by omega) h73471
  by_cases h73971 : i < 73971
  · exact icsRange358 i (by omega) h73971
  by_cases h74471 : i < 74471
  · exact icsRange359 i (by omega) h74471
  exact icsRange360 i (by omega) (by omega)

end Ant
