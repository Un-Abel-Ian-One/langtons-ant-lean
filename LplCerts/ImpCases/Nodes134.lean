import LplCerts.ImpCases.Data

/-! Node checks 275631–278630 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange835 : ∀ i, 275631 ≤ i → i < 276131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 275631 500 = true)

theorem icsRange836 : ∀ i, 276131 ≤ i → i < 276631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 276131 500 = true)

theorem icsRange837 : ∀ i, 276631 ≤ i → i < 277131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 276631 500 = true)

theorem icsRange838 : ∀ i, 277131 ≤ i → i < 277631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 277131 500 = true)

theorem icsRange839 : ∀ i, 277631 ≤ i → i < 278131 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 277631 500 = true)

theorem icsRange840 : ∀ i, 278131 ≤ i → i < 278631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 278131 500 = true)

theorem icsSpan134 : ∀ i, 275631 ≤ i → i < 278631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h276131 : i < 276131
  · exact icsRange835 i (by omega) h276131
  by_cases h276631 : i < 276631
  · exact icsRange836 i (by omega) h276631
  by_cases h277131 : i < 277131
  · exact icsRange837 i (by omega) h277131
  by_cases h277631 : i < 277631
  · exact icsRange838 i (by omega) h277631
  by_cases h278131 : i < 278131
  · exact icsRange839 i (by omega) h278131
  exact icsRange840 i (by omega) (by omega)

end Ant
