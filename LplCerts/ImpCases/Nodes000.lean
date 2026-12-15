import LplCerts.ImpCases.Data

/-! Node checks 0–117 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange0 : ∀ i, 0 ≤ i → i < 20 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 0 20 = true)

theorem icsRange1 : ∀ i, 20 ≤ i → i < 38 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 20 18 = true)

theorem icsRange2 : ∀ i, 38 ≤ i → i < 64 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38 26 = true)

theorem icsRange3 : ∀ i, 64 ≤ i → i < 83 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 64 19 = true)

theorem icsRange4 : ∀ i, 83 ≤ i → i < 118 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 83 35 = true)

theorem icsSpan0 : ∀ i, 0 ≤ i → i < 118 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h20 : i < 20
  · exact icsRange0 i (by omega) h20
  by_cases h38 : i < 38
  · exact icsRange1 i (by omega) h38
  by_cases h64 : i < 64
  · exact icsRange2 i (by omega) h64
  by_cases h83 : i < 83
  · exact icsRange3 i (by omega) h83
  exact icsRange4 i (by omega) (by omega)

end Ant
