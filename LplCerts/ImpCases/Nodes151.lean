import LplCerts.ImpCases.Data

/-! Node checks 337859–339233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange969 : ∀ i, 337859 ≤ i → i < 338295 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 337859 436 = true)

theorem icsRange970 : ∀ i, 338295 ≤ i → i < 338795 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 338295 500 = true)

theorem icsRange971 : ∀ i, 338795 ≤ i → i < 339178 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 338795 383 = true)

theorem icsRange972 : ∀ i, 339178 ≤ i → i < 339214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 339178 36 = true)

theorem icsRange973 : ∀ i, 339214 ≤ i → i < 339234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 339214 20 = true)

theorem icsSpan151 : ∀ i, 337859 ≤ i → i < 339234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h338295 : i < 338295
  · exact icsRange969 i (by omega) h338295
  by_cases h338795 : i < 338795
  · exact icsRange970 i (by omega) h338795
  by_cases h339178 : i < 339178
  · exact icsRange971 i (by omega) h339178
  by_cases h339214 : i < 339214
  · exact icsRange972 i (by omega) h339214
  exact icsRange973 i (by omega) (by omega)

end Ant
