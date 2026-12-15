import LplCerts.ImpCases.Data

/-! Node checks 49920–52659 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange284 : ∀ i, 49920 ≤ i → i < 50346 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 49920 426 = true)

theorem icsRange285 : ∀ i, 50346 ≤ i → i < 50737 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 50346 391 = true)

theorem icsRange286 : ∀ i, 50737 ≤ i → i < 51237 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 50737 500 = true)

theorem icsRange287 : ∀ i, 51237 ≤ i → i < 51737 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 51237 500 = true)

theorem icsRange288 : ∀ i, 51737 ≤ i → i < 52160 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 51737 423 = true)

theorem icsRange289 : ∀ i, 52160 ≤ i → i < 52660 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 52160 500 = true)

theorem icsSpan55 : ∀ i, 49920 ≤ i → i < 52660 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h50346 : i < 50346
  · exact icsRange284 i (by omega) h50346
  by_cases h50737 : i < 50737
  · exact icsRange285 i (by omega) h50737
  by_cases h51237 : i < 51237
  · exact icsRange286 i (by omega) h51237
  by_cases h51737 : i < 51737
  · exact icsRange287 i (by omega) h51737
  by_cases h52160 : i < 52160
  · exact icsRange288 i (by omega) h52160
  exact icsRange289 i (by omega) (by omega)

end Ant
