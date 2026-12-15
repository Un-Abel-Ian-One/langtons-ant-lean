import LplCerts.ImpCases.Data

/-! Node checks 231343–234328 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange736 : ∀ i, 231343 ≤ i → i < 231843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 231343 500 = true)

theorem icsRange737 : ∀ i, 231843 ≤ i → i < 232343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 231843 500 = true)

theorem icsRange738 : ∀ i, 232343 ≤ i → i < 232843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 232343 500 = true)

theorem icsRange739 : ∀ i, 232843 ≤ i → i < 233343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 232843 500 = true)

theorem icsRange740 : ∀ i, 233343 ≤ i → i < 233843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 233343 500 = true)

theorem icsRange741 : ∀ i, 233843 ≤ i → i < 234329 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 233843 486 = true)

theorem icsSpan121 : ∀ i, 231343 ≤ i → i < 234329 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h231843 : i < 231843
  · exact icsRange736 i (by omega) h231843
  by_cases h232343 : i < 232343
  · exact icsRange737 i (by omega) h232343
  by_cases h232843 : i < 232843
  · exact icsRange738 i (by omega) h232843
  by_cases h233343 : i < 233343
  · exact icsRange739 i (by omega) h233343
  by_cases h233843 : i < 233843
  · exact icsRange740 i (by omega) h233843
  exact icsRange741 i (by omega) (by omega)

end Ant
