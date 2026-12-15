import LplCerts.ImpCases.Data

/-! Node checks 246996–249995 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange772 : ∀ i, 246996 ≤ i → i < 247496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 246996 500 = true)

theorem icsRange773 : ∀ i, 247496 ≤ i → i < 247996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 247496 500 = true)

theorem icsRange774 : ∀ i, 247996 ≤ i → i < 248496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 247996 500 = true)

theorem icsRange775 : ∀ i, 248496 ≤ i → i < 248996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 248496 500 = true)

theorem icsRange776 : ∀ i, 248996 ≤ i → i < 249496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 248996 500 = true)

theorem icsRange777 : ∀ i, 249496 ≤ i → i < 249996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 249496 500 = true)

theorem icsSpan126 : ∀ i, 246996 ≤ i → i < 249996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h247496 : i < 247496
  · exact icsRange772 i (by omega) h247496
  by_cases h247996 : i < 247996
  · exact icsRange773 i (by omega) h247996
  by_cases h248496 : i < 248496
  · exact icsRange774 i (by omega) h248496
  by_cases h248996 : i < 248996
  · exact icsRange775 i (by omega) h248996
  by_cases h249496 : i < 249496
  · exact icsRange776 i (by omega) h249496
  exact icsRange777 i (by omega) (by omega)

end Ant
