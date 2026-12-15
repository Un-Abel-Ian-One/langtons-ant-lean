import LplCerts.ImpCases.Data

/-! Node checks 314459–319458 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange920 : ∀ i, 314459 ≤ i → i < 314959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 314459 500 = true)

theorem icsRange921 : ∀ i, 314959 ≤ i → i < 315459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 314959 500 = true)

theorem icsRange922 : ∀ i, 315459 ≤ i → i < 315959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 315459 500 = true)

theorem icsRange923 : ∀ i, 315959 ≤ i → i < 316459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 315959 500 = true)

theorem icsRange924 : ∀ i, 316459 ≤ i → i < 316959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 316459 500 = true)

theorem icsRange925 : ∀ i, 316959 ≤ i → i < 317459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 316959 500 = true)

theorem icsRange926 : ∀ i, 317459 ≤ i → i < 317959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 317459 500 = true)

theorem icsRange927 : ∀ i, 317959 ≤ i → i < 318459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 317959 500 = true)

theorem icsRange928 : ∀ i, 318459 ≤ i → i < 318959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 318459 500 = true)

theorem icsRange929 : ∀ i, 318959 ≤ i → i < 319459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 318959 500 = true)

theorem icsSpan145 : ∀ i, 314459 ≤ i → i < 319459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h314959 : i < 314959
  · exact icsRange920 i (by omega) h314959
  by_cases h315459 : i < 315459
  · exact icsRange921 i (by omega) h315459
  by_cases h315959 : i < 315959
  · exact icsRange922 i (by omega) h315959
  by_cases h316459 : i < 316459
  · exact icsRange923 i (by omega) h316459
  by_cases h316959 : i < 316959
  · exact icsRange924 i (by omega) h316959
  by_cases h317459 : i < 317459
  · exact icsRange925 i (by omega) h317459
  by_cases h317959 : i < 317959
  · exact icsRange926 i (by omega) h317959
  by_cases h318459 : i < 318459
  · exact icsRange927 i (by omega) h318459
  by_cases h318959 : i < 318959
  · exact icsRange928 i (by omega) h318959
  exact icsRange929 i (by omega) (by omega)

end Ant
