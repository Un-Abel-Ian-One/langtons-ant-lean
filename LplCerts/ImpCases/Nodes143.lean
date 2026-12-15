import LplCerts.ImpCases.Data

/-! Node checks 308003–309939 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange905 : ∀ i, 308003 ≤ i → i < 308503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 308003 500 = true)

theorem icsRange906 : ∀ i, 308503 ≤ i → i < 309003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 308503 500 = true)

theorem icsRange907 : ∀ i, 309003 ≤ i → i < 309503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 309003 500 = true)

theorem icsRange908 : ∀ i, 309503 ≤ i → i < 309749 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 309503 246 = true)

theorem icsRange909 : ∀ i, 309749 ≤ i → i < 309940 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 309749 191 = true)

theorem icsSpan143 : ∀ i, 308003 ≤ i → i < 309940 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h308503 : i < 308503
  · exact icsRange905 i (by omega) h308503
  by_cases h309003 : i < 309003
  · exact icsRange906 i (by omega) h309003
  by_cases h309503 : i < 309503
  · exact icsRange907 i (by omega) h309503
  by_cases h309749 : i < 309749
  · exact icsRange908 i (by omega) h309749
  exact icsRange909 i (by omega) (by omega)

end Ant
