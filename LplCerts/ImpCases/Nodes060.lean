import LplCerts.ImpCases.Data

/-! Node checks 59617–61699 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange314 : ∀ i, 59617 ≤ i → i < 60115 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 59617 498 = true)

theorem icsRange315 : ∀ i, 60115 ≤ i → i < 60615 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 60115 500 = true)

theorem icsRange316 : ∀ i, 60615 ≤ i → i < 61035 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 60615 420 = true)

theorem icsRange317 : ∀ i, 61035 ≤ i → i < 61382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 61035 347 = true)

theorem icsRange318 : ∀ i, 61382 ≤ i → i < 61700 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 61382 318 = true)

theorem icsSpan60 : ∀ i, 59617 ≤ i → i < 61700 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h60115 : i < 60115
  · exact icsRange314 i (by omega) h60115
  by_cases h60615 : i < 60615
  · exact icsRange315 i (by omega) h60615
  by_cases h61035 : i < 61035
  · exact icsRange316 i (by omega) h61035
  by_cases h61382 : i < 61382
  · exact icsRange317 i (by omega) h61382
  exact icsRange318 i (by omega) (by omega)

end Ant
