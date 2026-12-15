import LplCerts.ImpCases.Data

/-! Node checks 385792–390791 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1075 : ∀ i, 385792 ≤ i → i < 386292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 385792 500 = true)

theorem icsRange1076 : ∀ i, 386292 ≤ i → i < 386792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 386292 500 = true)

theorem icsRange1077 : ∀ i, 386792 ≤ i → i < 387292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 386792 500 = true)

theorem icsRange1078 : ∀ i, 387292 ≤ i → i < 387792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 387292 500 = true)

theorem icsRange1079 : ∀ i, 387792 ≤ i → i < 388292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 387792 500 = true)

theorem icsRange1080 : ∀ i, 388292 ≤ i → i < 388792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 388292 500 = true)

theorem icsRange1081 : ∀ i, 388792 ≤ i → i < 389292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 388792 500 = true)

theorem icsRange1082 : ∀ i, 389292 ≤ i → i < 389792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 389292 500 = true)

theorem icsRange1083 : ∀ i, 389792 ≤ i → i < 390292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 389792 500 = true)

theorem icsRange1084 : ∀ i, 390292 ≤ i → i < 390792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 390292 500 = true)

theorem icsSpan164 : ∀ i, 385792 ≤ i → i < 390792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h386292 : i < 386292
  · exact icsRange1075 i (by omega) h386292
  by_cases h386792 : i < 386792
  · exact icsRange1076 i (by omega) h386792
  by_cases h387292 : i < 387292
  · exact icsRange1077 i (by omega) h387292
  by_cases h387792 : i < 387792
  · exact icsRange1078 i (by omega) h387792
  by_cases h388292 : i < 388292
  · exact icsRange1079 i (by omega) h388292
  by_cases h388792 : i < 388792
  · exact icsRange1080 i (by omega) h388792
  by_cases h389292 : i < 389292
  · exact icsRange1081 i (by omega) h389292
  by_cases h389792 : i < 389792
  · exact icsRange1082 i (by omega) h389792
  by_cases h390292 : i < 390292
  · exact icsRange1083 i (by omega) h390292
  exact icsRange1084 i (by omega) (by omega)

end Ant
