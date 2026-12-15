import LplCerts.ImpCases.Data

/-! Node checks 382631–385791 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1067 : ∀ i, 382631 ≤ i → i < 382737 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 382631 106 = true)

theorem icsRange1068 : ∀ i, 382737 ≤ i → i < 382792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 382737 55 = true)

theorem icsRange1069 : ∀ i, 382792 ≤ i → i < 383292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 382792 500 = true)

theorem icsRange1070 : ∀ i, 383292 ≤ i → i < 383792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 383292 500 = true)

theorem icsRange1071 : ∀ i, 383792 ≤ i → i < 384292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 383792 500 = true)

theorem icsRange1072 : ∀ i, 384292 ≤ i → i < 384792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 384292 500 = true)

theorem icsRange1073 : ∀ i, 384792 ≤ i → i < 385292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 384792 500 = true)

theorem icsRange1074 : ∀ i, 385292 ≤ i → i < 385792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 385292 500 = true)

theorem icsSpan163 : ∀ i, 382631 ≤ i → i < 385792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h382737 : i < 382737
  · exact icsRange1067 i (by omega) h382737
  by_cases h382792 : i < 382792
  · exact icsRange1068 i (by omega) h382792
  by_cases h383292 : i < 383292
  · exact icsRange1069 i (by omega) h383292
  by_cases h383792 : i < 383792
  · exact icsRange1070 i (by omega) h383792
  by_cases h384292 : i < 384292
  · exact icsRange1071 i (by omega) h384292
  by_cases h384792 : i < 384792
  · exact icsRange1072 i (by omega) h384792
  by_cases h385292 : i < 385292
  · exact icsRange1073 i (by omega) h385292
  exact icsRange1074 i (by omega) (by omega)

end Ant
