import LplCerts.ImpCases.Data

/-! Node checks 644842–648602 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1607 : ∀ i, 644842 ≤ i → i < 645342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 644842 500 = true)

theorem icsRange1608 : ∀ i, 645342 ≤ i → i < 645842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 645342 500 = true)

theorem icsRange1609 : ∀ i, 645842 ≤ i → i < 646342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 645842 500 = true)

theorem icsRange1610 : ∀ i, 646342 ≤ i → i < 646842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 646342 500 = true)

theorem icsRange1611 : ∀ i, 646842 ≤ i → i < 647342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 646842 500 = true)

theorem icsRange1612 : ∀ i, 647342 ≤ i → i < 647842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 647342 500 = true)

theorem icsRange1613 : ∀ i, 647842 ≤ i → i < 648103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 647842 261 = true)

theorem icsRange1614 : ∀ i, 648103 ≤ i → i < 648603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 648103 500 = true)

theorem icsSpan226 : ∀ i, 644842 ≤ i → i < 648603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h645342 : i < 645342
  · exact icsRange1607 i (by omega) h645342
  by_cases h645842 : i < 645842
  · exact icsRange1608 i (by omega) h645842
  by_cases h646342 : i < 646342
  · exact icsRange1609 i (by omega) h646342
  by_cases h646842 : i < 646842
  · exact icsRange1610 i (by omega) h646842
  by_cases h647342 : i < 647342
  · exact icsRange1611 i (by omega) h647342
  by_cases h647842 : i < 647842
  · exact icsRange1612 i (by omega) h647842
  by_cases h648103 : i < 648103
  · exact icsRange1613 i (by omega) h648103
  exact icsRange1614 i (by omega) (by omega)

end Ant
