import LplCerts.ImpCases.Data

/-! Node checks 708113–712474 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1737 : ∀ i, 708113 ≤ i → i < 708613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 708113 500 = true)

theorem icsRange1738 : ∀ i, 708613 ≤ i → i < 708975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 708613 362 = true)

theorem icsRange1739 : ∀ i, 708975 ≤ i → i < 709475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 708975 500 = true)

theorem icsRange1740 : ∀ i, 709475 ≤ i → i < 709975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 709475 500 = true)

theorem icsRange1741 : ∀ i, 709975 ≤ i → i < 710475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 709975 500 = true)

theorem icsRange1742 : ∀ i, 710475 ≤ i → i < 710975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 710475 500 = true)

theorem icsRange1743 : ∀ i, 710975 ≤ i → i < 711475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 710975 500 = true)

theorem icsRange1744 : ∀ i, 711475 ≤ i → i < 711975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 711475 500 = true)

theorem icsRange1745 : ∀ i, 711975 ≤ i → i < 712475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 711975 500 = true)

theorem icsSpan242 : ∀ i, 708113 ≤ i → i < 712475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h708613 : i < 708613
  · exact icsRange1737 i (by omega) h708613
  by_cases h708975 : i < 708975
  · exact icsRange1738 i (by omega) h708975
  by_cases h709475 : i < 709475
  · exact icsRange1739 i (by omega) h709475
  by_cases h709975 : i < 709975
  · exact icsRange1740 i (by omega) h709975
  by_cases h710475 : i < 710475
  · exact icsRange1741 i (by omega) h710475
  by_cases h710975 : i < 710975
  · exact icsRange1742 i (by omega) h710975
  by_cases h711475 : i < 711475
  · exact icsRange1743 i (by omega) h711475
  by_cases h711975 : i < 711975
  · exact icsRange1744 i (by omega) h711975
  exact icsRange1745 i (by omega) (by omega)

end Ant
