import LplCerts.ImpCases.Data

/-! Node checks 12387–13360 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange130 : ∀ i, 12387 ≤ i → i < 12685 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 12387 298 = true)

theorem icsRange131 : ∀ i, 12685 ≤ i → i < 12848 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 12685 163 = true)

theorem icsRange132 : ∀ i, 12848 ≤ i → i < 13055 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 12848 207 = true)

theorem icsRange133 : ∀ i, 13055 ≤ i → i < 13234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13055 179 = true)

theorem icsRange134 : ∀ i, 13234 ≤ i → i < 13361 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13234 127 = true)

theorem icsSpan26 : ∀ i, 12387 ≤ i → i < 13361 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h12685 : i < 12685
  · exact icsRange130 i (by omega) h12685
  by_cases h12848 : i < 12848
  · exact icsRange131 i (by omega) h12848
  by_cases h13055 : i < 13055
  · exact icsRange132 i (by omega) h13055
  by_cases h13234 : i < 13234
  · exact icsRange133 i (by omega) h13234
  exact icsRange134 i (by omega) (by omega)

end Ant
