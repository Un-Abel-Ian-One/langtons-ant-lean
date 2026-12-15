import LplCerts.ImpCases.Data

/-! Node checks 712475–715974 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1746 : ∀ i, 712475 ≤ i → i < 712975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 712475 500 = true)

theorem icsRange1747 : ∀ i, 712975 ≤ i → i < 713475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 712975 500 = true)

theorem icsRange1748 : ∀ i, 713475 ≤ i → i < 713975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 713475 500 = true)

theorem icsRange1749 : ∀ i, 713975 ≤ i → i < 714475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 713975 500 = true)

theorem icsRange1750 : ∀ i, 714475 ≤ i → i < 714975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 714475 500 = true)

theorem icsRange1751 : ∀ i, 714975 ≤ i → i < 715475 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 714975 500 = true)

theorem icsRange1752 : ∀ i, 715475 ≤ i → i < 715975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 715475 500 = true)

theorem icsSpan243 : ∀ i, 712475 ≤ i → i < 715975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h712975 : i < 712975
  · exact icsRange1746 i (by omega) h712975
  by_cases h713475 : i < 713475
  · exact icsRange1747 i (by omega) h713475
  by_cases h713975 : i < 713975
  · exact icsRange1748 i (by omega) h713975
  by_cases h714475 : i < 714475
  · exact icsRange1749 i (by omega) h714475
  by_cases h714975 : i < 714975
  · exact icsRange1750 i (by omega) h714975
  by_cases h715475 : i < 715475
  · exact icsRange1751 i (by omega) h715475
  exact icsRange1752 i (by omega) (by omega)

end Ant
