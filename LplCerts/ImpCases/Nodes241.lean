import LplCerts.ImpCases.Data

/-! Node checks 704113–708112 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1729 : ∀ i, 704113 ≤ i → i < 704613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 704113 500 = true)

theorem icsRange1730 : ∀ i, 704613 ≤ i → i < 705113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 704613 500 = true)

theorem icsRange1731 : ∀ i, 705113 ≤ i → i < 705613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 705113 500 = true)

theorem icsRange1732 : ∀ i, 705613 ≤ i → i < 706113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 705613 500 = true)

theorem icsRange1733 : ∀ i, 706113 ≤ i → i < 706613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 706113 500 = true)

theorem icsRange1734 : ∀ i, 706613 ≤ i → i < 707113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 706613 500 = true)

theorem icsRange1735 : ∀ i, 707113 ≤ i → i < 707613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 707113 500 = true)

theorem icsRange1736 : ∀ i, 707613 ≤ i → i < 708113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 707613 500 = true)

theorem icsSpan241 : ∀ i, 704113 ≤ i → i < 708113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h704613 : i < 704613
  · exact icsRange1729 i (by omega) h704613
  by_cases h705113 : i < 705113
  · exact icsRange1730 i (by omega) h705113
  by_cases h705613 : i < 705613
  · exact icsRange1731 i (by omega) h705613
  by_cases h706113 : i < 706113
  · exact icsRange1732 i (by omega) h706113
  by_cases h706613 : i < 706613
  · exact icsRange1733 i (by omega) h706613
  by_cases h707113 : i < 707113
  · exact icsRange1734 i (by omega) h707113
  by_cases h707613 : i < 707613
  · exact icsRange1735 i (by omega) h707613
  exact icsRange1736 i (by omega) (by omega)

end Ant
