import LplCerts.ImpCases.Data

/-! Node checks 113584–115235 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange458 : ∀ i, 113584 ≤ i → i < 114074 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 113584 490 = true)

theorem icsRange459 : ∀ i, 114074 ≤ i → i < 114342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 114074 268 = true)

theorem icsRange460 : ∀ i, 114342 ≤ i → i < 114842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 114342 500 = true)

theorem icsRange461 : ∀ i, 114842 ≤ i → i < 115149 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 114842 307 = true)

theorem icsRange462 : ∀ i, 115149 ≤ i → i < 115236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 115149 87 = true)

theorem icsSpan83 : ∀ i, 113584 ≤ i → i < 115236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h114074 : i < 114074
  · exact icsRange458 i (by omega) h114074
  by_cases h114342 : i < 114342
  · exact icsRange459 i (by omega) h114342
  by_cases h114842 : i < 114842
  · exact icsRange460 i (by omega) h114842
  by_cases h115149 : i < 115149
  · exact icsRange461 i (by omega) h115149
  exact icsRange462 i (by omega) (by omega)

end Ant
