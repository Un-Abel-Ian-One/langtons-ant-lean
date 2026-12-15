import LplCerts.ImpCases.Data

/-! Node checks 17639–17793 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange160 : ∀ i, 17639 ≤ i → i < 17652 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17639 13 = true)

theorem icsRange161 : ∀ i, 17652 ≤ i → i < 17683 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17652 31 = true)

theorem icsRange162 : ∀ i, 17683 ≤ i → i < 17714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17683 31 = true)

theorem icsRange163 : ∀ i, 17714 ≤ i → i < 17732 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17714 18 = true)

theorem icsRange164 : ∀ i, 17732 ≤ i → i < 17794 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17732 62 = true)

theorem icsSpan32 : ∀ i, 17639 ≤ i → i < 17794 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h17652 : i < 17652
  · exact icsRange160 i (by omega) h17652
  by_cases h17683 : i < 17683
  · exact icsRange161 i (by omega) h17683
  by_cases h17714 : i < 17714
  · exact icsRange162 i (by omega) h17714
  by_cases h17732 : i < 17732
  · exact icsRange163 i (by omega) h17732
  exact icsRange164 i (by omega) (by omega)

end Ant
