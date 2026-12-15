import LplCerts.ImpCases.Data

/-! Node checks 115236–115618 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange463 : ∀ i, 115236 ≤ i → i < 115462 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115236 226 = true)

theorem icsRange464 : ∀ i, 115462 ≤ i → i < 115533 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115462 71 = true)

theorem icsRange465 : ∀ i, 115533 ≤ i → i < 115557 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115533 24 = true)

theorem icsRange466 : ∀ i, 115557 ≤ i → i < 115606 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115557 49 = true)

theorem icsRange467 : ∀ i, 115606 ≤ i → i < 115619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115606 13 = true)

theorem icsSpan84 : ∀ i, 115236 ≤ i → i < 115619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h115462 : i < 115462
  · exact icsRange463 i (by omega) h115462
  by_cases h115533 : i < 115533
  · exact icsRange464 i (by omega) h115533
  by_cases h115557 : i < 115557
  · exact icsRange465 i (by omega) h115557
  by_cases h115606 : i < 115606
  · exact icsRange466 i (by omega) h115606
  exact icsRange467 i (by omega) (by omega)

end Ant
