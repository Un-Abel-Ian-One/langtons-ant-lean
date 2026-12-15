import LplCerts.ImpCases.Data

/-! Node checks 67801–70235 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange338 : ∀ i, 67801 ≤ i → i < 68299 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 67801 498 = true)

theorem icsRange339 : ∀ i, 68299 ≤ i → i < 68736 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 68299 437 = true)

theorem icsRange340 : ∀ i, 68736 ≤ i → i < 69236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 68736 500 = true)

theorem icsRange341 : ∀ i, 69236 ≤ i → i < 69736 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 69236 500 = true)

theorem icsRange342 : ∀ i, 69736 ≤ i → i < 70236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 69736 500 = true)

theorem icsSpan64 : ∀ i, 67801 ≤ i → i < 70236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h68299 : i < 68299
  · exact icsRange338 i (by omega) h68299
  by_cases h68736 : i < 68736
  · exact icsRange339 i (by omega) h68736
  by_cases h69236 : i < 69236
  · exact icsRange340 i (by omega) h69236
  by_cases h69736 : i < 69736
  · exact icsRange341 i (by omega) h69736
  exact icsRange342 i (by omega) (by omega)

end Ant
