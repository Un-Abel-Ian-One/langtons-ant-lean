import LplCerts.ImpCases.Data

/-! Node checks 422758–425091 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1152 : ∀ i, 422758 ≤ i → i < 423258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 422758 500 = true)

theorem icsRange1153 : ∀ i, 423258 ≤ i → i < 423758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 423258 500 = true)

theorem icsRange1154 : ∀ i, 423758 ≤ i → i < 424258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 423758 500 = true)

theorem icsRange1155 : ∀ i, 424258 ≤ i → i < 424758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 424258 500 = true)

theorem icsRange1156 : ∀ i, 424758 ≤ i → i < 425092 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 424758 334 = true)

theorem icsSpan173 : ∀ i, 422758 ≤ i → i < 425092 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h423258 : i < 423258
  · exact icsRange1152 i (by omega) h423258
  by_cases h423758 : i < 423758
  · exact icsRange1153 i (by omega) h423758
  by_cases h424258 : i < 424258
  · exact icsRange1154 i (by omega) h424258
  by_cases h424758 : i < 424758
  · exact icsRange1155 i (by omega) h424758
  exact icsRange1156 i (by omega) (by omega)

end Ant
