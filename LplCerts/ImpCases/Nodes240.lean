import LplCerts.ImpCases.Data

/-! Node checks 700381–704112 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1721 : ∀ i, 700381 ≤ i → i < 700881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 700381 500 = true)

theorem icsRange1722 : ∀ i, 700881 ≤ i → i < 701381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 700881 500 = true)

theorem icsRange1723 : ∀ i, 701381 ≤ i → i < 701881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 701381 500 = true)

theorem icsRange1724 : ∀ i, 701881 ≤ i → i < 702113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 701881 232 = true)

theorem icsRange1725 : ∀ i, 702113 ≤ i → i < 702613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 702113 500 = true)

theorem icsRange1726 : ∀ i, 702613 ≤ i → i < 703113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 702613 500 = true)

theorem icsRange1727 : ∀ i, 703113 ≤ i → i < 703613 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 703113 500 = true)

theorem icsRange1728 : ∀ i, 703613 ≤ i → i < 704113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 703613 500 = true)

theorem icsSpan240 : ∀ i, 700381 ≤ i → i < 704113 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h700881 : i < 700881
  · exact icsRange1721 i (by omega) h700881
  by_cases h701381 : i < 701381
  · exact icsRange1722 i (by omega) h701381
  by_cases h701881 : i < 701881
  · exact icsRange1723 i (by omega) h701881
  by_cases h702113 : i < 702113
  · exact icsRange1724 i (by omega) h702113
  by_cases h702613 : i < 702613
  · exact icsRange1725 i (by omega) h702613
  by_cases h703113 : i < 703113
  · exact icsRange1726 i (by omega) h703113
  by_cases h703613 : i < 703613
  · exact icsRange1727 i (by omega) h703613
  exact icsRange1728 i (by omega) (by omega)

end Ant
