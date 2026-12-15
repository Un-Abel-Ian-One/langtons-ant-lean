import LplCerts.ImpCases.Data

/-! Node checks 61700–62633 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange319 : ∀ i, 61700 ≤ i → i < 61986 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 61700 286 = true)

theorem icsRange320 : ∀ i, 61986 ≤ i → i < 62198 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 61986 212 = true)

theorem icsRange321 : ∀ i, 62198 ≤ i → i < 62435 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62198 237 = true)

theorem icsRange322 : ∀ i, 62435 ≤ i → i < 62560 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62435 125 = true)

theorem icsRange323 : ∀ i, 62560 ≤ i → i < 62634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62560 74 = true)

theorem icsSpan61 : ∀ i, 61700 ≤ i → i < 62634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h61986 : i < 61986
  · exact icsRange319 i (by omega) h61986
  by_cases h62198 : i < 62198
  · exact icsRange320 i (by omega) h62198
  by_cases h62435 : i < 62435
  · exact icsRange321 i (by omega) h62435
  by_cases h62560 : i < 62560
  · exact icsRange322 i (by omega) h62560
  exact icsRange323 i (by omega) (by omega)

end Ant
