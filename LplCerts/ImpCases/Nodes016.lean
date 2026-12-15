import LplCerts.ImpCases.Data

/-! Node checks 5311–5798 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange80 : ∀ i, 5311 ≤ i → i < 5520 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5311 209 = true)

theorem icsRange81 : ∀ i, 5520 ≤ i → i < 5598 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5520 78 = true)

theorem icsRange82 : ∀ i, 5598 ≤ i → i < 5645 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5598 47 = true)

theorem icsRange83 : ∀ i, 5645 ≤ i → i < 5746 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5645 101 = true)

theorem icsRange84 : ∀ i, 5746 ≤ i → i < 5799 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5746 53 = true)

theorem icsSpan16 : ∀ i, 5311 ≤ i → i < 5799 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h5520 : i < 5520
  · exact icsRange80 i (by omega) h5520
  by_cases h5598 : i < 5598
  · exact icsRange81 i (by omega) h5598
  by_cases h5645 : i < 5645
  · exact icsRange82 i (by omega) h5645
  by_cases h5746 : i < 5746
  · exact icsRange83 i (by omega) h5746
  exact icsRange84 i (by omega) (by omega)

end Ant
