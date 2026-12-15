import LplCerts.ImpCases.Data

/-! Node checks 46175–46397 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange271 : ∀ i, 46175 ≤ i → i < 46272 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46175 97 = true)

theorem icsRange272 : ∀ i, 46272 ≤ i → i < 46296 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46272 24 = true)

theorem icsRange273 : ∀ i, 46296 ≤ i → i < 46348 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46296 52 = true)

theorem icsRange274 : ∀ i, 46348 ≤ i → i < 46363 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46348 15 = true)

theorem icsRange275 : ∀ i, 46363 ≤ i → i < 46398 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46363 35 = true)

theorem icsSpan53 : ∀ i, 46175 ≤ i → i < 46398 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h46272 : i < 46272
  · exact icsRange271 i (by omega) h46272
  by_cases h46296 : i < 46296
  · exact icsRange272 i (by omega) h46296
  by_cases h46348 : i < 46348
  · exact icsRange273 i (by omega) h46348
  by_cases h46363 : i < 46363
  · exact icsRange274 i (by omega) h46363
  exact icsRange275 i (by omega) (by omega)

end Ant
