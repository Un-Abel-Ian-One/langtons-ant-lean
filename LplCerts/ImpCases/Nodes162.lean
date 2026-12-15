import LplCerts.ImpCases.Data

/-! Node checks 379875–382630 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1061 : ∀ i, 379875 ≤ i → i < 380375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 379875 500 = true)

theorem icsRange1062 : ∀ i, 380375 ≤ i → i < 380875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 380375 500 = true)

theorem icsRange1063 : ∀ i, 380875 ≤ i → i < 381375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 380875 500 = true)

theorem icsRange1064 : ∀ i, 381375 ≤ i → i < 381875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 381375 500 = true)

theorem icsRange1065 : ∀ i, 381875 ≤ i → i < 382375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 381875 500 = true)

theorem icsRange1066 : ∀ i, 382375 ≤ i → i < 382631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 382375 256 = true)

theorem icsSpan162 : ∀ i, 379875 ≤ i → i < 382631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h380375 : i < 380375
  · exact icsRange1061 i (by omega) h380375
  by_cases h380875 : i < 380875
  · exact icsRange1062 i (by omega) h380875
  by_cases h381375 : i < 381375
  · exact icsRange1063 i (by omega) h381375
  by_cases h381875 : i < 381875
  · exact icsRange1064 i (by omega) h381875
  by_cases h382375 : i < 382375
  · exact icsRange1065 i (by omega) h382375
  exact icsRange1066 i (by omega) (by omega)

end Ant
