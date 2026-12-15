import LplCerts.ImpCases.Data

/-! Node checks 121119–124118 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange479 : ∀ i, 121119 ≤ i → i < 121619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 121119 500 = true)

theorem icsRange480 : ∀ i, 121619 ≤ i → i < 122119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 121619 500 = true)

theorem icsRange481 : ∀ i, 122119 ≤ i → i < 122619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 122119 500 = true)

theorem icsRange482 : ∀ i, 122619 ≤ i → i < 123119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 122619 500 = true)

theorem icsRange483 : ∀ i, 123119 ≤ i → i < 123619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 123119 500 = true)

theorem icsRange484 : ∀ i, 123619 ≤ i → i < 124119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 123619 500 = true)

theorem icsSpan86 : ∀ i, 121119 ≤ i → i < 124119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h121619 : i < 121619
  · exact icsRange479 i (by omega) h121619
  by_cases h122119 : i < 122119
  · exact icsRange480 i (by omega) h122119
  by_cases h122619 : i < 122619
  · exact icsRange481 i (by omega) h122619
  by_cases h123119 : i < 123119
  · exact icsRange482 i (by omega) h123119
  by_cases h123619 : i < 123619
  · exact icsRange483 i (by omega) h123619
  exact icsRange484 i (by omega) (by omega)

end Ant
