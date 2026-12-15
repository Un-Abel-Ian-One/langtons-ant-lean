import LplCerts.ImpCases.Data

/-! Node checks 293741–295036 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange873 : ∀ i, 293741 ≤ i → i < 294241 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 293741 500 = true)

theorem icsRange874 : ∀ i, 294241 ≤ i → i < 294513 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 294241 272 = true)

theorem icsRange875 : ∀ i, 294513 ≤ i → i < 294750 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 294513 237 = true)

theorem icsRange876 : ∀ i, 294750 ≤ i → i < 294863 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 294750 113 = true)

theorem icsRange877 : ∀ i, 294863 ≤ i → i < 295037 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 294863 174 = true)

theorem icsSpan139 : ∀ i, 293741 ≤ i → i < 295037 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h294241 : i < 294241
  · exact icsRange873 i (by omega) h294241
  by_cases h294513 : i < 294513
  · exact icsRange874 i (by omega) h294513
  by_cases h294750 : i < 294750
  · exact icsRange875 i (by omega) h294750
  by_cases h294863 : i < 294863
  · exact icsRange876 i (by omega) h294863
  exact icsRange877 i (by omega) (by omega)

end Ant
