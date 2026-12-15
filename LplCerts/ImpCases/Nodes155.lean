import LplCerts.ImpCases.Data

/-! Node checks 352685–353713 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1001 : ∀ i, 352685 ≤ i → i < 353185 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 352685 500 = true)

theorem icsRange1002 : ∀ i, 353185 ≤ i → i < 353556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 353185 371 = true)

theorem icsRange1003 : ∀ i, 353556 ≤ i → i < 353679 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 353556 123 = true)

theorem icsRange1004 : ∀ i, 353679 ≤ i → i < 353698 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 353679 19 = true)

theorem icsRange1005 : ∀ i, 353698 ≤ i → i < 353714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 353698 16 = true)

theorem icsSpan155 : ∀ i, 352685 ≤ i → i < 353714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h353185 : i < 353185
  · exact icsRange1001 i (by omega) h353185
  by_cases h353556 : i < 353556
  · exact icsRange1002 i (by omega) h353556
  by_cases h353679 : i < 353679
  · exact icsRange1003 i (by omega) h353679
  by_cases h353698 : i < 353698
  · exact icsRange1004 i (by omega) h353698
  exact icsRange1005 i (by omega) (by omega)

end Ant
