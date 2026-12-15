import LplCerts.ImpCases.Data

/-! Node checks 687543–692542 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1695 : ∀ i, 687543 ≤ i → i < 688043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 687543 500 = true)

theorem icsRange1696 : ∀ i, 688043 ≤ i → i < 688543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 688043 500 = true)

theorem icsRange1697 : ∀ i, 688543 ≤ i → i < 689043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 688543 500 = true)

theorem icsRange1698 : ∀ i, 689043 ≤ i → i < 689543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 689043 500 = true)

theorem icsRange1699 : ∀ i, 689543 ≤ i → i < 690043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 689543 500 = true)

theorem icsRange1700 : ∀ i, 690043 ≤ i → i < 690543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 690043 500 = true)

theorem icsRange1701 : ∀ i, 690543 ≤ i → i < 691043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 690543 500 = true)

theorem icsRange1702 : ∀ i, 691043 ≤ i → i < 691543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 691043 500 = true)

theorem icsRange1703 : ∀ i, 691543 ≤ i → i < 692043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 691543 500 = true)

theorem icsRange1704 : ∀ i, 692043 ≤ i → i < 692543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 692043 500 = true)

theorem icsSpan237 : ∀ i, 687543 ≤ i → i < 692543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h688043 : i < 688043
  · exact icsRange1695 i (by omega) h688043
  by_cases h688543 : i < 688543
  · exact icsRange1696 i (by omega) h688543
  by_cases h689043 : i < 689043
  · exact icsRange1697 i (by omega) h689043
  by_cases h689543 : i < 689543
  · exact icsRange1698 i (by omega) h689543
  by_cases h690043 : i < 690043
  · exact icsRange1699 i (by omega) h690043
  by_cases h690543 : i < 690543
  · exact icsRange1700 i (by omega) h690543
  by_cases h691043 : i < 691043
  · exact icsRange1701 i (by omega) h691043
  by_cases h691543 : i < 691543
  · exact icsRange1702 i (by omega) h691543
  by_cases h692043 : i < 692043
  · exact icsRange1703 i (by omega) h692043
  exact icsRange1704 i (by omega) (by omega)

end Ant
