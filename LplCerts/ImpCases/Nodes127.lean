import LplCerts.ImpCases.Data

/-! Node checks 249996–251225 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange778 : ∀ i, 249996 ≤ i → i < 250496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 249996 500 = true)

theorem icsRange779 : ∀ i, 250496 ≤ i → i < 250722 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 250496 226 = true)

theorem icsRange780 : ∀ i, 250722 ≤ i → i < 251117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 250722 395 = true)

theorem icsRange781 : ∀ i, 251117 ≤ i → i < 251195 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 251117 78 = true)

theorem icsRange782 : ∀ i, 251195 ≤ i → i < 251226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 251195 31 = true)

theorem icsSpan127 : ∀ i, 249996 ≤ i → i < 251226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h250496 : i < 250496
  · exact icsRange778 i (by omega) h250496
  by_cases h250722 : i < 250722
  · exact icsRange779 i (by omega) h250722
  by_cases h251117 : i < 251117
  · exact icsRange780 i (by omega) h251117
  by_cases h251195 : i < 251195
  · exact icsRange781 i (by omega) h251195
  exact icsRange782 i (by omega) (by omega)

end Ant
