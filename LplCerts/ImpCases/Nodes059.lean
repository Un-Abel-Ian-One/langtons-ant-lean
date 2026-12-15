import LplCerts.ImpCases.Data

/-! Node checks 55617–59616 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange306 : ∀ i, 55617 ≤ i → i < 56117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 55617 500 = true)

theorem icsRange307 : ∀ i, 56117 ≤ i → i < 56617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 56117 500 = true)

theorem icsRange308 : ∀ i, 56617 ≤ i → i < 57117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 56617 500 = true)

theorem icsRange309 : ∀ i, 57117 ≤ i → i < 57617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 57117 500 = true)

theorem icsRange310 : ∀ i, 57617 ≤ i → i < 58117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 57617 500 = true)

theorem icsRange311 : ∀ i, 58117 ≤ i → i < 58617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 58117 500 = true)

theorem icsRange312 : ∀ i, 58617 ≤ i → i < 59117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 58617 500 = true)

theorem icsRange313 : ∀ i, 59117 ≤ i → i < 59617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 59117 500 = true)

theorem icsSpan59 : ∀ i, 55617 ≤ i → i < 59617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h56117 : i < 56117
  · exact icsRange306 i (by omega) h56117
  by_cases h56617 : i < 56617
  · exact icsRange307 i (by omega) h56617
  by_cases h57117 : i < 57117
  · exact icsRange308 i (by omega) h57117
  by_cases h57617 : i < 57617
  · exact icsRange309 i (by omega) h57617
  by_cases h58117 : i < 58117
  · exact icsRange310 i (by omega) h58117
  by_cases h58617 : i < 58617
  · exact icsRange311 i (by omega) h58617
  by_cases h59117 : i < 59117
  · exact icsRange312 i (by omega) h59117
  exact icsRange313 i (by omega) (by omega)

end Ant
