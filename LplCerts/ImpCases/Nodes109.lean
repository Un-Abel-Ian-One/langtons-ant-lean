import LplCerts.ImpCases.Data

/-! Node checks 191109–193825 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange644 : ∀ i, 191109 ≤ i → i < 191609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 191109 500 = true)

theorem icsRange645 : ∀ i, 191609 ≤ i → i < 192109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 191609 500 = true)

theorem icsRange646 : ∀ i, 192109 ≤ i → i < 192609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 192109 500 = true)

theorem icsRange647 : ∀ i, 192609 ≤ i → i < 193017 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 192609 408 = true)

theorem icsRange648 : ∀ i, 193017 ≤ i → i < 193517 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 193017 500 = true)

theorem icsRange649 : ∀ i, 193517 ≤ i → i < 193826 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 193517 309 = true)

theorem icsSpan109 : ∀ i, 191109 ≤ i → i < 193826 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h191609 : i < 191609
  · exact icsRange644 i (by omega) h191609
  by_cases h192109 : i < 192109
  · exact icsRange645 i (by omega) h192109
  by_cases h192609 : i < 192609
  · exact icsRange646 i (by omega) h192609
  by_cases h193017 : i < 193017
  · exact icsRange647 i (by omega) h193017
  by_cases h193517 : i < 193517
  · exact icsRange648 i (by omega) h193517
  exact icsRange649 i (by omega) (by omega)

end Ant
