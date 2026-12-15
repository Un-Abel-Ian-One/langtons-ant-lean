import LplCerts.ImpCases.Data

/-! Node checks 118–245 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange5 : ∀ i, 118 ≤ i → i < 135 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 118 17 = true)

theorem icsRange6 : ∀ i, 135 ≤ i → i < 156 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 135 21 = true)

theorem icsRange7 : ∀ i, 156 ≤ i → i < 197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 156 41 = true)

theorem icsRange8 : ∀ i, 197 ≤ i → i < 220 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 197 23 = true)

theorem icsRange9 : ∀ i, 220 ≤ i → i < 246 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 220 26 = true)

theorem icsSpan1 : ∀ i, 118 ≤ i → i < 246 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h135 : i < 135
  · exact icsRange5 i (by omega) h135
  by_cases h156 : i < 156
  · exact icsRange6 i (by omega) h156
  by_cases h197 : i < 197
  · exact icsRange7 i (by omega) h197
  by_cases h220 : i < 220
  · exact icsRange8 i (by omega) h220
  exact icsRange9 i (by omega) (by omega)

end Ant
