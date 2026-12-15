import LplCerts.ImpCases.Data

/-! Node checks 724882–728381 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1771 : ∀ i, 724882 ≤ i → i < 725382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 724882 500 = true)

theorem icsRange1772 : ∀ i, 725382 ≤ i → i < 725882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 725382 500 = true)

theorem icsRange1773 : ∀ i, 725882 ≤ i → i < 726382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 725882 500 = true)

theorem icsRange1774 : ∀ i, 726382 ≤ i → i < 726882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 726382 500 = true)

theorem icsRange1775 : ∀ i, 726882 ≤ i → i < 727382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 726882 500 = true)

theorem icsRange1776 : ∀ i, 727382 ≤ i → i < 727882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 727382 500 = true)

theorem icsRange1777 : ∀ i, 727882 ≤ i → i < 728382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 727882 500 = true)

theorem icsSpan246 : ∀ i, 724882 ≤ i → i < 728382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h725382 : i < 725382
  · exact icsRange1771 i (by omega) h725382
  by_cases h725882 : i < 725882
  · exact icsRange1772 i (by omega) h725882
  by_cases h726382 : i < 726382
  · exact icsRange1773 i (by omega) h726382
  by_cases h726882 : i < 726882
  · exact icsRange1774 i (by omega) h726882
  by_cases h727382 : i < 727382
  · exact icsRange1775 i (by omega) h727382
  by_cases h727882 : i < 727882
  · exact icsRange1776 i (by omega) h727882
  exact icsRange1777 i (by omega) (by omega)

end Ant
