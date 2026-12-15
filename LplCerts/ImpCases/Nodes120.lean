import LplCerts.ImpCases.Data

/-! Node checks 225843–231342 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange725 : ∀ i, 225843 ≤ i → i < 226343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 225843 500 = true)

theorem icsRange726 : ∀ i, 226343 ≤ i → i < 226843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 226343 500 = true)

theorem icsRange727 : ∀ i, 226843 ≤ i → i < 227343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 226843 500 = true)

theorem icsRange728 : ∀ i, 227343 ≤ i → i < 227843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 227343 500 = true)

theorem icsRange729 : ∀ i, 227843 ≤ i → i < 228343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 227843 500 = true)

theorem icsRange730 : ∀ i, 228343 ≤ i → i < 228843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 228343 500 = true)

theorem icsRange731 : ∀ i, 228843 ≤ i → i < 229343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 228843 500 = true)

theorem icsRange732 : ∀ i, 229343 ≤ i → i < 229843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 229343 500 = true)

theorem icsRange733 : ∀ i, 229843 ≤ i → i < 230343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 229843 500 = true)

theorem icsRange734 : ∀ i, 230343 ≤ i → i < 230843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 230343 500 = true)

theorem icsRange735 : ∀ i, 230843 ≤ i → i < 231343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 230843 500 = true)

theorem icsSpan120 : ∀ i, 225843 ≤ i → i < 231343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h226343 : i < 226343
  · exact icsRange725 i (by omega) h226343
  by_cases h226843 : i < 226843
  · exact icsRange726 i (by omega) h226843
  by_cases h227343 : i < 227343
  · exact icsRange727 i (by omega) h227343
  by_cases h227843 : i < 227843
  · exact icsRange728 i (by omega) h227843
  by_cases h228343 : i < 228343
  · exact icsRange729 i (by omega) h228343
  by_cases h228843 : i < 228843
  · exact icsRange730 i (by omega) h228843
  by_cases h229343 : i < 229343
  · exact icsRange731 i (by omega) h229343
  by_cases h229843 : i < 229843
  · exact icsRange732 i (by omega) h229843
  by_cases h230343 : i < 230343
  · exact icsRange733 i (by omega) h230343
  by_cases h230843 : i < 230843
  · exact icsRange734 i (by omega) h230843
  exact icsRange735 i (by omega) (by omega)

end Ant
