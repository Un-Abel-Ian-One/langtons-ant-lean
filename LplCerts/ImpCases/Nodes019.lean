import LplCerts.ImpCases.Data

/-! Node checks 6903–7705 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange95 : ∀ i, 6903 ≤ i → i < 7062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 6903 159 = true)

theorem icsRange96 : ∀ i, 7062 ≤ i → i < 7220 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7062 158 = true)

theorem icsRange97 : ∀ i, 7220 ≤ i → i < 7470 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7220 250 = true)

theorem icsRange98 : ∀ i, 7470 ≤ i → i < 7592 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7470 122 = true)

theorem icsRange99 : ∀ i, 7592 ≤ i → i < 7706 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7592 114 = true)

theorem icsSpan19 : ∀ i, 6903 ≤ i → i < 7706 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h7062 : i < 7062
  · exact icsRange95 i (by omega) h7062
  by_cases h7220 : i < 7220
  · exact icsRange96 i (by omega) h7220
  by_cases h7470 : i < 7470
  · exact icsRange97 i (by omega) h7470
  by_cases h7592 : i < 7592
  · exact icsRange98 i (by omega) h7592
  exact icsRange99 i (by omega) (by omega)

end Ant
