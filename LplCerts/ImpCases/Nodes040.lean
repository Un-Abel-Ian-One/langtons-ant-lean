import LplCerts.ImpCases.Data

/-! Node checks 27079–27285 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange201 : ∀ i, 27079 ≤ i → i < 27140 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27079 61 = true)

theorem icsRange202 : ∀ i, 27140 ≤ i → i < 27208 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27140 68 = true)

theorem icsRange203 : ∀ i, 27208 ≤ i → i < 27224 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27208 16 = true)

theorem icsRange204 : ∀ i, 27224 ≤ i → i < 27273 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27224 49 = true)

theorem icsRange205 : ∀ i, 27273 ≤ i → i < 27286 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27273 13 = true)

theorem icsSpan40 : ∀ i, 27079 ≤ i → i < 27286 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h27140 : i < 27140
  · exact icsRange201 i (by omega) h27140
  by_cases h27208 : i < 27208
  · exact icsRange202 i (by omega) h27208
  by_cases h27224 : i < 27224
  · exact icsRange203 i (by omega) h27224
  by_cases h27273 : i < 27273
  · exact icsRange204 i (by omega) h27273
  exact icsRange205 i (by omega) (by omega)

end Ant
