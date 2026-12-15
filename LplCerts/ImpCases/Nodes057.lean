import LplCerts.ImpCases.Data

/-! Node checks 53952–54488 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange295 : ∀ i, 53952 ≤ i → i < 54166 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 53952 214 = true)

theorem icsRange296 : ∀ i, 54166 ≤ i → i < 54328 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54166 162 = true)

theorem icsRange297 : ∀ i, 54328 ≤ i → i < 54366 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54328 38 = true)

theorem icsRange298 : ∀ i, 54366 ≤ i → i < 54412 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54366 46 = true)

theorem icsRange299 : ∀ i, 54412 ≤ i → i < 54489 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54412 77 = true)

theorem icsSpan57 : ∀ i, 53952 ≤ i → i < 54489 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h54166 : i < 54166
  · exact icsRange295 i (by omega) h54166
  by_cases h54328 : i < 54328
  · exact icsRange296 i (by omega) h54328
  by_cases h54366 : i < 54366
  · exact icsRange297 i (by omega) h54366
  by_cases h54412 : i < 54412
  · exact icsRange298 i (by omega) h54412
  exact icsRange299 i (by omega) (by omega)

end Ant
