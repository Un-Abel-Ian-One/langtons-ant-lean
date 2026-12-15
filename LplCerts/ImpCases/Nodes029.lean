import LplCerts.ImpCases.Data

/-! Node checks 14671–16463 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange145 : ∀ i, 14671 ≤ i → i < 15171 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 14671 500 = true)

theorem icsRange146 : ∀ i, 15171 ≤ i → i < 15602 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 15171 431 = true)

theorem icsRange147 : ∀ i, 15602 ≤ i → i < 15975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 15602 373 = true)

theorem icsRange148 : ∀ i, 15975 ≤ i → i < 16209 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 15975 234 = true)

theorem icsRange149 : ∀ i, 16209 ≤ i → i < 16464 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 16209 255 = true)

theorem icsSpan29 : ∀ i, 14671 ≤ i → i < 16464 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h15171 : i < 15171
  · exact icsRange145 i (by omega) h15171
  by_cases h15602 : i < 15602
  · exact icsRange146 i (by omega) h15602
  by_cases h15975 : i < 15975
  · exact icsRange147 i (by omega) h15975
  by_cases h16209 : i < 16209
  · exact icsRange148 i (by omega) h16209
  exact icsRange149 i (by omega) (by omega)

end Ant
