import LplCerts.ImpCases.Data

/-! Node checks 92325–92852 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange404 : ∀ i, 92325 ≤ i → i < 92610 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92325 285 = true)

theorem icsRange405 : ∀ i, 92610 ≤ i → i < 92693 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92610 83 = true)

theorem icsRange406 : ∀ i, 92693 ≤ i → i < 92780 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92693 87 = true)

theorem icsRange407 : ∀ i, 92780 ≤ i → i < 92827 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92780 47 = true)

theorem icsRange408 : ∀ i, 92827 ≤ i → i < 92853 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92827 26 = true)

theorem icsSpan75 : ∀ i, 92325 ≤ i → i < 92853 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h92610 : i < 92610
  · exact icsRange404 i (by omega) h92610
  by_cases h92693 : i < 92693
  · exact icsRange405 i (by omega) h92693
  by_cases h92780 : i < 92780
  · exact icsRange406 i (by omega) h92780
  by_cases h92827 : i < 92827
  · exact icsRange407 i (by omega) h92827
  exact icsRange408 i (by omega) (by omega)

end Ant
