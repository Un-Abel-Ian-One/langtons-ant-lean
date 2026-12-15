import LplCerts.ImpCases.Data

/-! Node checks 13361–13724 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange135 : ∀ i, 13361 ≤ i → i < 13586 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13361 225 = true)

theorem icsRange136 : ∀ i, 13586 ≤ i → i < 13628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13586 42 = true)

theorem icsRange137 : ∀ i, 13628 ≤ i → i < 13678 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13628 50 = true)

theorem icsRange138 : ∀ i, 13678 ≤ i → i < 13692 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13678 14 = true)

theorem icsRange139 : ∀ i, 13692 ≤ i → i < 13725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13692 33 = true)

theorem icsSpan27 : ∀ i, 13361 ≤ i → i < 13725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h13586 : i < 13586
  · exact icsRange135 i (by omega) h13586
  by_cases h13628 : i < 13628
  · exact icsRange136 i (by omega) h13628
  by_cases h13678 : i < 13678
  · exact icsRange137 i (by omega) h13678
  by_cases h13692 : i < 13692
  · exact icsRange138 i (by omega) h13692
  exact icsRange139 i (by omega) (by omega)

end Ant
