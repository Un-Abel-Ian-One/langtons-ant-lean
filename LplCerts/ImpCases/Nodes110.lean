import LplCerts.ImpCases.Data

/-! Node checks 193826–195433 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange650 : ∀ i, 193826 ≤ i → i < 193896 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 193826 70 = true)

theorem icsRange651 : ∀ i, 193896 ≤ i → i < 193984 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 193896 88 = true)

theorem icsRange652 : ∀ i, 193984 ≤ i → i < 194002 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 193984 18 = true)

theorem icsRange653 : ∀ i, 194002 ≤ i → i < 194434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 194002 432 = true)

theorem icsRange654 : ∀ i, 194434 ≤ i → i < 194934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 194434 500 = true)

theorem icsRange655 : ∀ i, 194934 ≤ i → i < 195434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 194934 500 = true)

theorem icsSpan110 : ∀ i, 193826 ≤ i → i < 195434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h193896 : i < 193896
  · exact icsRange650 i (by omega) h193896
  by_cases h193984 : i < 193984
  · exact icsRange651 i (by omega) h193984
  by_cases h194002 : i < 194002
  · exact icsRange652 i (by omega) h194002
  by_cases h194434 : i < 194434
  · exact icsRange653 i (by omega) h194434
  by_cases h194934 : i < 194934
  · exact icsRange654 i (by omega) h194934
  exact icsRange655 i (by omega) (by omega)

end Ant
