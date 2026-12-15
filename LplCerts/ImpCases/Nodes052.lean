import LplCerts.ImpCases.Data

/-! Node checks 45337–46174 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange266 : ∀ i, 45337 ≤ i → i < 45505 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 45337 168 = true)

theorem icsRange267 : ∀ i, 45505 ≤ i → i < 45637 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 45505 132 = true)

theorem icsRange268 : ∀ i, 45637 ≤ i → i < 45813 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 45637 176 = true)

theorem icsRange269 : ∀ i, 45813 ≤ i → i < 46057 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 45813 244 = true)

theorem icsRange270 : ∀ i, 46057 ≤ i → i < 46175 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 46057 118 = true)

theorem icsSpan52 : ∀ i, 45337 ≤ i → i < 46175 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h45505 : i < 45505
  · exact icsRange266 i (by omega) h45505
  by_cases h45637 : i < 45637
  · exact icsRange267 i (by omega) h45637
  by_cases h45813 : i < 45813
  · exact icsRange268 i (by omega) h45813
  by_cases h46057 : i < 46057
  · exact icsRange269 i (by omega) h46057
  exact icsRange270 i (by omega) (by omega)

end Ant
