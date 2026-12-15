import LplCerts.ImpCases.Data

/-! Node checks 1304–1730 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange35 : ∀ i, 1304 ≤ i → i < 1316 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1304 12 = true)

theorem icsRange36 : ∀ i, 1316 ≤ i → i < 1452 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1316 136 = true)

theorem icsRange37 : ∀ i, 1452 ≤ i → i < 1599 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1452 147 = true)

theorem icsRange38 : ∀ i, 1599 ≤ i → i < 1642 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1599 43 = true)

theorem icsRange39 : ∀ i, 1642 ≤ i → i < 1731 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1642 89 = true)

theorem icsSpan7 : ∀ i, 1304 ≤ i → i < 1731 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h1316 : i < 1316
  · exact icsRange35 i (by omega) h1316
  by_cases h1452 : i < 1452
  · exact icsRange36 i (by omega) h1452
  by_cases h1599 : i < 1599
  · exact icsRange37 i (by omega) h1599
  by_cases h1642 : i < 1642
  · exact icsRange38 i (by omega) h1642
  exact icsRange39 i (by omega) (by omega)

end Ant
