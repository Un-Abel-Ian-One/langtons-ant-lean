import LplCerts.ImpCases.Data

/-! Node checks 165339–166578 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange583 : ∀ i, 165339 ≤ i → i < 165768 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 165339 429 = true)

theorem icsRange584 : ∀ i, 165768 ≤ i → i < 166075 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 165768 307 = true)

theorem icsRange585 : ∀ i, 166075 ≤ i → i < 166423 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166075 348 = true)

theorem icsRange586 : ∀ i, 166423 ≤ i → i < 166551 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166423 128 = true)

theorem icsRange587 : ∀ i, 166551 ≤ i → i < 166579 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 166551 28 = true)

theorem icsSpan101 : ∀ i, 165339 ≤ i → i < 166579 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h165768 : i < 165768
  · exact icsRange583 i (by omega) h165768
  by_cases h166075 : i < 166075
  · exact icsRange584 i (by omega) h166075
  by_cases h166423 : i < 166423
  · exact icsRange585 i (by omega) h166423
  by_cases h166551 : i < 166551
  · exact icsRange586 i (by omega) h166551
  exact icsRange587 i (by omega) (by omega)

end Ant
