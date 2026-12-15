import LplCerts.ImpCases.Data

/-! Node checks 71843–72407 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange348 : ∀ i, 71843 ≤ i → i < 71925 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 71843 82 = true)

theorem icsRange349 : ∀ i, 71925 ≤ i → i < 72111 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 71925 186 = true)

theorem icsRange350 : ∀ i, 72111 ≤ i → i < 72257 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72111 146 = true)

theorem icsRange351 : ∀ i, 72257 ≤ i → i < 72287 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72257 30 = true)

theorem icsRange352 : ∀ i, 72287 ≤ i → i < 72408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 72287 121 = true)

theorem icsSpan66 : ∀ i, 71843 ≤ i → i < 72408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h71925 : i < 71925
  · exact icsRange348 i (by omega) h71925
  by_cases h72111 : i < 72111
  · exact icsRange349 i (by omega) h72111
  by_cases h72257 : i < 72257
  · exact icsRange350 i (by omega) h72257
  by_cases h72287 : i < 72287
  · exact icsRange351 i (by omega) h72287
  exact icsRange352 i (by omega) (by omega)

end Ant
