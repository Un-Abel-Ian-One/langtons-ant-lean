import LplCerts.ImpCases.Data

/-! Node checks 46398–49919 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange276 : ∀ i, 46398 ≤ i → i < 46420 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46398 22 = true)

theorem icsRange277 : ∀ i, 46420 ≤ i → i < 46920 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46420 500 = true)

theorem icsRange278 : ∀ i, 46920 ≤ i → i < 47420 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46920 500 = true)

theorem icsRange279 : ∀ i, 47420 ≤ i → i < 47920 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 47420 500 = true)

theorem icsRange280 : ∀ i, 47920 ≤ i → i < 48420 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 47920 500 = true)

theorem icsRange281 : ∀ i, 48420 ≤ i → i < 48920 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 48420 500 = true)

theorem icsRange282 : ∀ i, 48920 ≤ i → i < 49420 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 48920 500 = true)

theorem icsRange283 : ∀ i, 49420 ≤ i → i < 49920 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 49420 500 = true)

theorem icsSpan54 : ∀ i, 46398 ≤ i → i < 49920 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h46420 : i < 46420
  · exact icsRange276 i (by omega) h46420
  by_cases h46920 : i < 46920
  · exact icsRange277 i (by omega) h46920
  by_cases h47420 : i < 47420
  · exact icsRange278 i (by omega) h47420
  by_cases h47920 : i < 47920
  · exact icsRange279 i (by omega) h47920
  by_cases h48420 : i < 48420
  · exact icsRange280 i (by omega) h48420
  by_cases h48920 : i < 48920
  · exact icsRange281 i (by omega) h48920
  by_cases h49420 : i < 49420
  · exact icsRange282 i (by omega) h49420
  exact icsRange283 i (by omega) (by omega)

end Ant
