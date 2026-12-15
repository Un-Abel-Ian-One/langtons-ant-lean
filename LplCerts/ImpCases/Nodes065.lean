import LplCerts.ImpCases.Data

/-! Node checks 70236–71842 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange343 : ∀ i, 70236 ≤ i → i < 70736 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 70236 500 = true)

theorem icsRange344 : ∀ i, 70736 ≤ i → i < 71065 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 70736 329 = true)

theorem icsRange345 : ∀ i, 71065 ≤ i → i < 71489 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 71065 424 = true)

theorem icsRange346 : ∀ i, 71489 ≤ i → i < 71781 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 71489 292 = true)

theorem icsRange347 : ∀ i, 71781 ≤ i → i < 71843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 71781 62 = true)

theorem icsSpan65 : ∀ i, 70236 ≤ i → i < 71843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h70736 : i < 70736
  · exact icsRange343 i (by omega) h70736
  by_cases h71065 : i < 71065
  · exact icsRange344 i (by omega) h71065
  by_cases h71489 : i < 71489
  · exact icsRange345 i (by omega) h71489
  by_cases h71781 : i < 71781
  · exact icsRange346 i (by omega) h71781
  exact icsRange347 i (by omega) (by omega)

end Ant
