import LplCerts.ImpCases.Data

/-! Node checks 656381–661005 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1631 : ∀ i, 656381 ≤ i → i < 656506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 656381 125 = true)

theorem icsRange1632 : ∀ i, 656506 ≤ i → i < 657006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 656506 500 = true)

theorem icsRange1633 : ∀ i, 657006 ≤ i → i < 657506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 657006 500 = true)

theorem icsRange1634 : ∀ i, 657506 ≤ i → i < 658006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 657506 500 = true)

theorem icsRange1635 : ∀ i, 658006 ≤ i → i < 658506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 658006 500 = true)

theorem icsRange1636 : ∀ i, 658506 ≤ i → i < 659006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 658506 500 = true)

theorem icsRange1637 : ∀ i, 659006 ≤ i → i < 659506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 659006 500 = true)

theorem icsRange1638 : ∀ i, 659506 ≤ i → i < 660006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 659506 500 = true)

theorem icsRange1639 : ∀ i, 660006 ≤ i → i < 660506 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 660006 500 = true)

theorem icsRange1640 : ∀ i, 660506 ≤ i → i < 661006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 660506 500 = true)

theorem icsSpan229 : ∀ i, 656381 ≤ i → i < 661006 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h656506 : i < 656506
  · exact icsRange1631 i (by omega) h656506
  by_cases h657006 : i < 657006
  · exact icsRange1632 i (by omega) h657006
  by_cases h657506 : i < 657506
  · exact icsRange1633 i (by omega) h657506
  by_cases h658006 : i < 658006
  · exact icsRange1634 i (by omega) h658006
  by_cases h658506 : i < 658506
  · exact icsRange1635 i (by omega) h658506
  by_cases h659006 : i < 659006
  · exact icsRange1636 i (by omega) h659006
  by_cases h659506 : i < 659506
  · exact icsRange1637 i (by omega) h659506
  by_cases h660006 : i < 660006
  · exact icsRange1638 i (by omega) h660006
  by_cases h660506 : i < 660506
  · exact icsRange1639 i (by omega) h660506
  exact icsRange1640 i (by omega) (by omega)

end Ant
