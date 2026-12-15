import LplCerts.ImpCases.Data

/-! Node checks 21539–21866 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange175 : ∀ i, 21539 ≤ i → i < 21665 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21539 126 = true)

theorem icsRange176 : ∀ i, 21665 ≤ i → i < 21758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21665 93 = true)

theorem icsRange177 : ∀ i, 21758 ≤ i → i < 21810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21758 52 = true)

theorem icsRange178 : ∀ i, 21810 ≤ i → i < 21834 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21810 24 = true)

theorem icsRange179 : ∀ i, 21834 ≤ i → i < 21867 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21834 33 = true)

theorem icsSpan35 : ∀ i, 21539 ≤ i → i < 21867 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h21665 : i < 21665
  · exact icsRange175 i (by omega) h21665
  by_cases h21758 : i < 21758
  · exact icsRange176 i (by omega) h21758
  by_cases h21810 : i < 21810
  · exact icsRange177 i (by omega) h21810
  by_cases h21834 : i < 21834
  · exact icsRange178 i (by omega) h21834
  exact icsRange179 i (by omega) (by omega)

end Ant
