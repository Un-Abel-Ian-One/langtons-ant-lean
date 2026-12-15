import LplCerts.ImpCases.Data

/-! Node checks 278631–280514 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange841 : ∀ i, 278631 ≤ i → i < 279129 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 278631 498 = true)

theorem icsRange842 : ∀ i, 279129 ≤ i → i < 279629 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 279129 500 = true)

theorem icsRange843 : ∀ i, 279629 ≤ i → i < 280129 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 279629 500 = true)

theorem icsRange844 : ∀ i, 280129 ≤ i → i < 280285 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 280129 156 = true)

theorem icsRange845 : ∀ i, 280285 ≤ i → i < 280515 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 280285 230 = true)

theorem icsSpan135 : ∀ i, 278631 ≤ i → i < 280515 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h279129 : i < 279129
  · exact icsRange841 i (by omega) h279129
  by_cases h279629 : i < 279629
  · exact icsRange842 i (by omega) h279629
  by_cases h280129 : i < 280129
  · exact icsRange843 i (by omega) h280129
  by_cases h280285 : i < 280285
  · exact icsRange844 i (by omega) h280285
  exact icsRange845 i (by omega) (by omega)

end Ant
