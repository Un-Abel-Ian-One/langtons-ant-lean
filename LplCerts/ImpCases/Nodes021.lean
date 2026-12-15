import LplCerts.ImpCases.Data

/-! Node checks 7967–9060 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange105 : ∀ i, 7967 ≤ i → i < 7998 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7967 31 = true)

theorem icsRange106 : ∀ i, 7998 ≤ i → i < 8018 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7998 20 = true)

theorem icsRange107 : ∀ i, 8018 ≤ i → i < 8070 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 8018 52 = true)

theorem icsRange108 : ∀ i, 8070 ≤ i → i < 8570 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 8070 500 = true)

theorem icsRange109 : ∀ i, 8570 ≤ i → i < 9061 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 8570 491 = true)

theorem icsSpan21 : ∀ i, 7967 ≤ i → i < 9061 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h7998 : i < 7998
  · exact icsRange105 i (by omega) h7998
  by_cases h8018 : i < 8018
  · exact icsRange106 i (by omega) h8018
  by_cases h8070 : i < 8070
  · exact icsRange107 i (by omega) h8070
  by_cases h8570 : i < 8570
  · exact icsRange108 i (by omega) h8570
  exact icsRange109 i (by omega) (by omega)

end Ant
