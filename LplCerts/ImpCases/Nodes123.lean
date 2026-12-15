import LplCerts.ImpCases.Data

/-! Node checks 236374–237495 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange747 : ∀ i, 236374 ≤ i → i < 236410 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236374 36 = true)

theorem icsRange748 : ∀ i, 236410 ≤ i → i < 236472 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236410 62 = true)

theorem icsRange749 : ∀ i, 236472 ≤ i → i < 236484 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236472 12 = true)

theorem icsRange750 : ∀ i, 236484 ≤ i → i < 236496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236484 12 = true)

theorem icsRange751 : ∀ i, 236496 ≤ i → i < 236996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236496 500 = true)

theorem icsRange752 : ∀ i, 236996 ≤ i → i < 237496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236996 500 = true)

theorem icsSpan123 : ∀ i, 236374 ≤ i → i < 237496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h236410 : i < 236410
  · exact icsRange747 i (by omega) h236410
  by_cases h236472 : i < 236472
  · exact icsRange748 i (by omega) h236472
  by_cases h236484 : i < 236484
  · exact icsRange749 i (by omega) h236484
  by_cases h236496 : i < 236496
  · exact icsRange750 i (by omega) h236496
  by_cases h236996 : i < 236996
  · exact icsRange751 i (by omega) h236996
  exact icsRange752 i (by omega) (by omega)

end Ant
