import LplCerts.ImpCases.Data

/-! Node checks 115619–121118 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange468 : ∀ i, 115619 ≤ i → i < 116119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115619 500 = true)

theorem icsRange469 : ∀ i, 116119 ≤ i → i < 116619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 116119 500 = true)

theorem icsRange470 : ∀ i, 116619 ≤ i → i < 117119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 116619 500 = true)

theorem icsRange471 : ∀ i, 117119 ≤ i → i < 117619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 117119 500 = true)

theorem icsRange472 : ∀ i, 117619 ≤ i → i < 118119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 117619 500 = true)

theorem icsRange473 : ∀ i, 118119 ≤ i → i < 118619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 118119 500 = true)

theorem icsRange474 : ∀ i, 118619 ≤ i → i < 119119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 118619 500 = true)

theorem icsRange475 : ∀ i, 119119 ≤ i → i < 119619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 119119 500 = true)

theorem icsRange476 : ∀ i, 119619 ≤ i → i < 120119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 119619 500 = true)

theorem icsRange477 : ∀ i, 120119 ≤ i → i < 120619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 120119 500 = true)

theorem icsRange478 : ∀ i, 120619 ≤ i → i < 121119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 120619 500 = true)

theorem icsSpan85 : ∀ i, 115619 ≤ i → i < 121119 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h116119 : i < 116119
  · exact icsRange468 i (by omega) h116119
  by_cases h116619 : i < 116619
  · exact icsRange469 i (by omega) h116619
  by_cases h117119 : i < 117119
  · exact icsRange470 i (by omega) h117119
  by_cases h117619 : i < 117619
  · exact icsRange471 i (by omega) h117619
  by_cases h118119 : i < 118119
  · exact icsRange472 i (by omega) h118119
  by_cases h118619 : i < 118619
  · exact icsRange473 i (by omega) h118619
  by_cases h119119 : i < 119119
  · exact icsRange474 i (by omega) h119119
  by_cases h119619 : i < 119619
  · exact icsRange475 i (by omega) h119619
  by_cases h120119 : i < 120119
  · exact icsRange476 i (by omega) h120119
  by_cases h120619 : i < 120619
  · exact icsRange477 i (by omega) h120619
  exact icsRange478 i (by omega) (by omega)

end Ant
