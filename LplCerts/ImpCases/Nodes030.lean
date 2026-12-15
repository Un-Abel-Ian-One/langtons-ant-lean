import LplCerts.ImpCases.Data

/-! Node checks 16464–17253 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange150 : ∀ i, 16464 ≤ i → i < 16617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 16464 153 = true)

theorem icsRange151 : ∀ i, 16617 ≤ i → i < 16753 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 16617 136 = true)

theorem icsRange152 : ∀ i, 16753 ≤ i → i < 16849 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 16753 96 = true)

theorem icsRange153 : ∀ i, 16849 ≤ i → i < 17065 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 16849 216 = true)

theorem icsRange154 : ∀ i, 17065 ≤ i → i < 17254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17065 189 = true)

theorem icsSpan30 : ∀ i, 16464 ≤ i → i < 17254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h16617 : i < 16617
  · exact icsRange150 i (by omega) h16617
  by_cases h16753 : i < 16753
  · exact icsRange151 i (by omega) h16753
  by_cases h16849 : i < 16849
  · exact icsRange152 i (by omega) h16849
  by_cases h17065 : i < 17065
  · exact icsRange153 i (by omega) h17065
  exact icsRange154 i (by omega) (by omega)

end Ant
