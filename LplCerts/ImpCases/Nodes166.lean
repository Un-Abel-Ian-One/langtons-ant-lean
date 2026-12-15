import LplCerts.ImpCases.Data

/-! Node checks 394292–396983 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1092 : ∀ i, 394292 ≤ i → i < 394792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 394292 500 = true)

theorem icsRange1093 : ∀ i, 394792 ≤ i → i < 395292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 394792 500 = true)

theorem icsRange1094 : ∀ i, 395292 ≤ i → i < 395792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 395292 500 = true)

theorem icsRange1095 : ∀ i, 395792 ≤ i → i < 396292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 395792 500 = true)

theorem icsRange1096 : ∀ i, 396292 ≤ i → i < 396782 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 396292 490 = true)

theorem icsRange1097 : ∀ i, 396782 ≤ i → i < 396984 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 396782 202 = true)

theorem icsSpan166 : ∀ i, 394292 ≤ i → i < 396984 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h394792 : i < 394792
  · exact icsRange1092 i (by omega) h394792
  by_cases h395292 : i < 395292
  · exact icsRange1093 i (by omega) h395292
  by_cases h395792 : i < 395792
  · exact icsRange1094 i (by omega) h395792
  by_cases h396292 : i < 396292
  · exact icsRange1095 i (by omega) h396292
  by_cases h396782 : i < 396782
  · exact icsRange1096 i (by omega) h396782
  exact icsRange1097 i (by omega) (by omega)

end Ant
