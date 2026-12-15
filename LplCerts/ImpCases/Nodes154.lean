import LplCerts.ImpCases.Data

/-! Node checks 349734–352684 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange995 : ∀ i, 349734 ≤ i → i < 350234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 349734 500 = true)

theorem icsRange996 : ∀ i, 350234 ≤ i → i < 350734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 350234 500 = true)

theorem icsRange997 : ∀ i, 350734 ≤ i → i < 351234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 350734 500 = true)

theorem icsRange998 : ∀ i, 351234 ≤ i → i < 351734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 351234 500 = true)

theorem icsRange999 : ∀ i, 351734 ≤ i → i < 352185 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 351734 451 = true)

theorem icsRange1000 : ∀ i, 352185 ≤ i → i < 352685 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 352185 500 = true)

theorem icsSpan154 : ∀ i, 349734 ≤ i → i < 352685 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h350234 : i < 350234
  · exact icsRange995 i (by omega) h350234
  by_cases h350734 : i < 350734
  · exact icsRange996 i (by omega) h350734
  by_cases h351234 : i < 351234
  · exact icsRange997 i (by omega) h351234
  by_cases h351734 : i < 351734
  · exact icsRange998 i (by omega) h351734
  by_cases h352185 : i < 352185
  · exact icsRange999 i (by omega) h352185
  exact icsRange1000 i (by omega) (by omega)

end Ant
