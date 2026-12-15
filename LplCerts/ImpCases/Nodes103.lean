import LplCerts.ImpCases.Data

/-! Node checks 170628–175127 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange598 : ∀ i, 170628 ≤ i → i < 171128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 170628 500 = true)

theorem icsRange599 : ∀ i, 171128 ≤ i → i < 171628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 171128 500 = true)

theorem icsRange600 : ∀ i, 171628 ≤ i → i < 172128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 171628 500 = true)

theorem icsRange601 : ∀ i, 172128 ≤ i → i < 172628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 172128 500 = true)

theorem icsRange602 : ∀ i, 172628 ≤ i → i < 173128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 172628 500 = true)

theorem icsRange603 : ∀ i, 173128 ≤ i → i < 173628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 173128 500 = true)

theorem icsRange604 : ∀ i, 173628 ≤ i → i < 174128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 173628 500 = true)

theorem icsRange605 : ∀ i, 174128 ≤ i → i < 174628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 174128 500 = true)

theorem icsRange606 : ∀ i, 174628 ≤ i → i < 175128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 174628 500 = true)

theorem icsSpan103 : ∀ i, 170628 ≤ i → i < 175128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h171128 : i < 171128
  · exact icsRange598 i (by omega) h171128
  by_cases h171628 : i < 171628
  · exact icsRange599 i (by omega) h171628
  by_cases h172128 : i < 172128
  · exact icsRange600 i (by omega) h172128
  by_cases h172628 : i < 172628
  · exact icsRange601 i (by omega) h172628
  by_cases h173128 : i < 173128
  · exact icsRange602 i (by omega) h173128
  by_cases h173628 : i < 173628
  · exact icsRange603 i (by omega) h173628
  by_cases h174128 : i < 174128
  · exact icsRange604 i (by omega) h174128
  by_cases h174628 : i < 174628
  · exact icsRange605 i (by omega) h174628
  exact icsRange606 i (by omega) (by omega)

end Ant
