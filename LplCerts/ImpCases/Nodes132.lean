import LplCerts.ImpCases.Data

/-! Node checks 265631–271130 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange815 : ∀ i, 265631 ≤ i → i < 266131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 265631 500 = true)

theorem icsRange816 : ∀ i, 266131 ≤ i → i < 266631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 266131 500 = true)

theorem icsRange817 : ∀ i, 266631 ≤ i → i < 267131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 266631 500 = true)

theorem icsRange818 : ∀ i, 267131 ≤ i → i < 267631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 267131 500 = true)

theorem icsRange819 : ∀ i, 267631 ≤ i → i < 268131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 267631 500 = true)

theorem icsRange820 : ∀ i, 268131 ≤ i → i < 268631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 268131 500 = true)

theorem icsRange821 : ∀ i, 268631 ≤ i → i < 269131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 268631 500 = true)

theorem icsRange822 : ∀ i, 269131 ≤ i → i < 269631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 269131 500 = true)

theorem icsRange823 : ∀ i, 269631 ≤ i → i < 270131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 269631 500 = true)

theorem icsRange824 : ∀ i, 270131 ≤ i → i < 270631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 270131 500 = true)

theorem icsRange825 : ∀ i, 270631 ≤ i → i < 271131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 270631 500 = true)

theorem icsSpan132 : ∀ i, 265631 ≤ i → i < 271131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h266131 : i < 266131
  · exact icsRange815 i (by omega) h266131
  by_cases h266631 : i < 266631
  · exact icsRange816 i (by omega) h266631
  by_cases h267131 : i < 267131
  · exact icsRange817 i (by omega) h267131
  by_cases h267631 : i < 267631
  · exact icsRange818 i (by omega) h267631
  by_cases h268131 : i < 268131
  · exact icsRange819 i (by omega) h268131
  by_cases h268631 : i < 268631
  · exact icsRange820 i (by omega) h268631
  by_cases h269131 : i < 269131
  · exact icsRange821 i (by omega) h269131
  by_cases h269631 : i < 269631
  · exact icsRange822 i (by omega) h269631
  by_cases h270131 : i < 270131
  · exact icsRange823 i (by omega) h270131
  by_cases h270631 : i < 270631
  · exact icsRange824 i (by omega) h270631
  exact icsRange825 i (by omega) (by omega)

end Ant
