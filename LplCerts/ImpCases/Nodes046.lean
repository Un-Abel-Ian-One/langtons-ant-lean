import LplCerts.ImpCases.Data

/-! Node checks 35378–37611 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange234 : ∀ i, 35378 ≤ i → i < 35819 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 35378 441 = true)

theorem icsRange235 : ∀ i, 35819 ≤ i → i < 36214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 35819 395 = true)

theorem icsRange236 : ∀ i, 36214 ≤ i → i < 36686 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 36214 472 = true)

theorem icsRange237 : ∀ i, 36686 ≤ i → i < 37186 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 36686 500 = true)

theorem icsRange238 : ∀ i, 37186 ≤ i → i < 37612 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 37186 426 = true)

theorem icsSpan46 : ∀ i, 35378 ≤ i → i < 37612 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h35819 : i < 35819
  · exact icsRange234 i (by omega) h35819
  by_cases h36214 : i < 36214
  · exact icsRange235 i (by omega) h36214
  by_cases h36686 : i < 36686
  · exact icsRange236 i (by omega) h36686
  by_cases h37186 : i < 37186
  · exact icsRange237 i (by omega) h37186
  exact icsRange238 i (by omega) (by omega)

end Ant
