import LplCerts.ImpCases.Data

/-! Node checks 175128–178627 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange607 : ∀ i, 175128 ≤ i → i < 175628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 175128 500 = true)

theorem icsRange608 : ∀ i, 175628 ≤ i → i < 176128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 175628 500 = true)

theorem icsRange609 : ∀ i, 176128 ≤ i → i < 176628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 176128 500 = true)

theorem icsRange610 : ∀ i, 176628 ≤ i → i < 177128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 176628 500 = true)

theorem icsRange611 : ∀ i, 177128 ≤ i → i < 177628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 177128 500 = true)

theorem icsRange612 : ∀ i, 177628 ≤ i → i < 178128 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 177628 500 = true)

theorem icsRange613 : ∀ i, 178128 ≤ i → i < 178628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 178128 500 = true)

theorem icsSpan104 : ∀ i, 175128 ≤ i → i < 178628 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h175628 : i < 175628
  · exact icsRange607 i (by omega) h175628
  by_cases h176128 : i < 176128
  · exact icsRange608 i (by omega) h176128
  by_cases h176628 : i < 176628
  · exact icsRange609 i (by omega) h176628
  by_cases h177128 : i < 177128
  · exact icsRange610 i (by omega) h177128
  by_cases h177628 : i < 177628
  · exact icsRange611 i (by omega) h177628
  by_cases h178128 : i < 178128
  · exact icsRange612 i (by omega) h178128
  exact icsRange613 i (by omega) (by omega)

end Ant
