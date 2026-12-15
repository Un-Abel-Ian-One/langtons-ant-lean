import LplCerts.ImpCases.Data

/-! Node checks 672117–676616 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1664 : ∀ i, 672117 ≤ i → i < 672617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 672117 500 = true)

theorem icsRange1665 : ∀ i, 672617 ≤ i → i < 673117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 672617 500 = true)

theorem icsRange1666 : ∀ i, 673117 ≤ i → i < 673617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 673117 500 = true)

theorem icsRange1667 : ∀ i, 673617 ≤ i → i < 674117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 673617 500 = true)

theorem icsRange1668 : ∀ i, 674117 ≤ i → i < 674617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 674117 500 = true)

theorem icsRange1669 : ∀ i, 674617 ≤ i → i < 675117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 674617 500 = true)

theorem icsRange1670 : ∀ i, 675117 ≤ i → i < 675617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 675117 500 = true)

theorem icsRange1671 : ∀ i, 675617 ≤ i → i < 676117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 675617 500 = true)

theorem icsRange1672 : ∀ i, 676117 ≤ i → i < 676617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 676117 500 = true)

theorem icsSpan233 : ∀ i, 672117 ≤ i → i < 676617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h672617 : i < 672617
  · exact icsRange1664 i (by omega) h672617
  by_cases h673117 : i < 673117
  · exact icsRange1665 i (by omega) h673117
  by_cases h673617 : i < 673617
  · exact icsRange1666 i (by omega) h673617
  by_cases h674117 : i < 674117
  · exact icsRange1667 i (by omega) h674117
  by_cases h674617 : i < 674617
  · exact icsRange1668 i (by omega) h674617
  by_cases h675117 : i < 675117
  · exact icsRange1669 i (by omega) h675117
  by_cases h675617 : i < 675617
  · exact icsRange1670 i (by omega) h675617
  by_cases h676117 : i < 676117
  · exact icsRange1671 i (by omega) h676117
  exact icsRange1672 i (by omega) (by omega)

end Ant
