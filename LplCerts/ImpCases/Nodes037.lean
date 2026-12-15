import LplCerts.ImpCases.Data

/-! Node checks 22200–25104 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange185 : ∀ i, 22200 ≤ i → i < 22700 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 22200 500 = true)

theorem icsRange186 : ∀ i, 22700 ≤ i → i < 23200 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 22700 500 = true)

theorem icsRange187 : ∀ i, 23200 ≤ i → i < 23646 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 23200 446 = true)

theorem icsRange188 : ∀ i, 23646 ≤ i → i < 24126 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 23646 480 = true)

theorem icsRange189 : ∀ i, 24126 ≤ i → i < 24626 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 24126 500 = true)

theorem icsRange190 : ∀ i, 24626 ≤ i → i < 25105 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 24626 479 = true)

theorem icsSpan37 : ∀ i, 22200 ≤ i → i < 25105 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h22700 : i < 22700
  · exact icsRange185 i (by omega) h22700
  by_cases h23200 : i < 23200
  · exact icsRange186 i (by omega) h23200
  by_cases h23646 : i < 23646
  · exact icsRange187 i (by omega) h23646
  by_cases h24126 : i < 24126
  · exact icsRange188 i (by omega) h24126
  by_cases h24626 : i < 24626
  · exact icsRange189 i (by omega) h24626
  exact icsRange190 i (by omega) (by omega)

end Ant
