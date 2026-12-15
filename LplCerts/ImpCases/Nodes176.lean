import LplCerts.ImpCases.Data

/-! Node checks 434954–438453 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1177 : ∀ i, 434954 ≤ i → i < 435454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 434954 500 = true)

theorem icsRange1178 : ∀ i, 435454 ≤ i → i < 435954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 435454 500 = true)

theorem icsRange1179 : ∀ i, 435954 ≤ i → i < 436454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 435954 500 = true)

theorem icsRange1180 : ∀ i, 436454 ≤ i → i < 436954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 436454 500 = true)

theorem icsRange1181 : ∀ i, 436954 ≤ i → i < 437454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 436954 500 = true)

theorem icsRange1182 : ∀ i, 437454 ≤ i → i < 437954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 437454 500 = true)

theorem icsRange1183 : ∀ i, 437954 ≤ i → i < 438454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 437954 500 = true)

theorem icsSpan176 : ∀ i, 434954 ≤ i → i < 438454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h435454 : i < 435454
  · exact icsRange1177 i (by omega) h435454
  by_cases h435954 : i < 435954
  · exact icsRange1178 i (by omega) h435954
  by_cases h436454 : i < 436454
  · exact icsRange1179 i (by omega) h436454
  by_cases h436954 : i < 436954
  · exact icsRange1180 i (by omega) h436954
  by_cases h437454 : i < 437454
  · exact icsRange1181 i (by omega) h437454
  by_cases h437954 : i < 437954
  · exact icsRange1182 i (by omega) h437954
  exact icsRange1183 i (by omega) (by omega)

end Ant
