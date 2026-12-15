import LplCerts.ImpCases.Data

/-! Node checks 110584–113583 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange452 : ∀ i, 110584 ≤ i → i < 111084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 110584 500 = true)

theorem icsRange453 : ∀ i, 111084 ≤ i → i < 111584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 111084 500 = true)

theorem icsRange454 : ∀ i, 111584 ≤ i → i < 112084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 111584 500 = true)

theorem icsRange455 : ∀ i, 112084 ≤ i → i < 112584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 112084 500 = true)

theorem icsRange456 : ∀ i, 112584 ≤ i → i < 113084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 112584 500 = true)

theorem icsRange457 : ∀ i, 113084 ≤ i → i < 113584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 113084 500 = true)

theorem icsSpan82 : ∀ i, 110584 ≤ i → i < 113584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h111084 : i < 111084
  · exact icsRange452 i (by omega) h111084
  by_cases h111584 : i < 111584
  · exact icsRange453 i (by omega) h111584
  by_cases h112084 : i < 112084
  · exact icsRange454 i (by omega) h112084
  by_cases h112584 : i < 112584
  · exact icsRange455 i (by omega) h112584
  by_cases h113084 : i < 113084
  · exact icsRange456 i (by omega) h113084
  exact icsRange457 i (by omega) (by omega)

end Ant
