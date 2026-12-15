import LplCerts.ImpCases.Data

/-! Node checks 43216–45336 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange261 : ∀ i, 43216 ≤ i → i < 43647 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 43216 431 = true)

theorem icsRange262 : ∀ i, 43647 ≤ i → i < 44147 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 43647 500 = true)

theorem icsRange263 : ∀ i, 44147 ≤ i → i < 44647 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 44147 500 = true)

theorem icsRange264 : ∀ i, 44647 ≤ i → i < 44884 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 44647 237 = true)

theorem icsRange265 : ∀ i, 44884 ≤ i → i < 45337 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 44884 453 = true)

theorem icsSpan51 : ∀ i, 43216 ≤ i → i < 45337 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h43647 : i < 43647
  · exact icsRange261 i (by omega) h43647
  by_cases h44147 : i < 44147
  · exact icsRange262 i (by omega) h44147
  by_cases h44647 : i < 44647
  · exact icsRange263 i (by omega) h44647
  by_cases h44884 : i < 44884
  · exact icsRange264 i (by omega) h44884
  exact icsRange265 i (by omega) (by omega)

end Ant
