import LplCerts.ImpCases.Data

/-! Node checks 150267–152445 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange547 : ∀ i, 150267 ≤ i → i < 150767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 150267 500 = true)

theorem icsRange548 : ∀ i, 150767 ≤ i → i < 151267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 150767 500 = true)

theorem icsRange549 : ∀ i, 151267 ≤ i → i < 151767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 151267 500 = true)

theorem icsRange550 : ∀ i, 151767 ≤ i → i < 152261 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 151767 494 = true)

theorem icsRange551 : ∀ i, 152261 ≤ i → i < 152446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152261 185 = true)

theorem icsSpan96 : ∀ i, 150267 ≤ i → i < 152446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h150767 : i < 150767
  · exact icsRange547 i (by omega) h150767
  by_cases h151267 : i < 151267
  · exact icsRange548 i (by omega) h151267
  by_cases h151767 : i < 151767
  · exact icsRange549 i (by omega) h151767
  by_cases h152261 : i < 152261
  · exact icsRange550 i (by omega) h152261
  exact icsRange551 i (by omega) (by omega)

end Ant
