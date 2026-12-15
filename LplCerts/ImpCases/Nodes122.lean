import LplCerts.ImpCases.Data

/-! Node checks 234329–236373 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange742 : ∀ i, 234329 ≤ i → i < 234829 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 234329 500 = true)

theorem icsRange743 : ∀ i, 234829 ≤ i → i < 235329 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 234829 500 = true)

theorem icsRange744 : ∀ i, 235329 ≤ i → i < 235823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 235329 494 = true)

theorem icsRange745 : ∀ i, 235823 ≤ i → i < 236020 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 235823 197 = true)

theorem icsRange746 : ∀ i, 236020 ≤ i → i < 236374 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 236020 354 = true)

theorem icsSpan122 : ∀ i, 234329 ≤ i → i < 236374 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h234829 : i < 234829
  · exact icsRange742 i (by omega) h234829
  by_cases h235329 : i < 235329
  · exact icsRange743 i (by omega) h235329
  by_cases h235823 : i < 235823
  · exact icsRange744 i (by omega) h235823
  by_cases h236020 : i < 236020
  · exact icsRange745 i (by omega) h236020
  exact icsRange746 i (by omega) (by omega)

end Ant
