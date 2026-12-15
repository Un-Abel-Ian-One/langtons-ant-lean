import LplCerts.ImpCases.Data

/-! Node checks 639842–644841 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1597 : ∀ i, 639842 ≤ i → i < 640342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 639842 500 = true)

theorem icsRange1598 : ∀ i, 640342 ≤ i → i < 640842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 640342 500 = true)

theorem icsRange1599 : ∀ i, 640842 ≤ i → i < 641342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 640842 500 = true)

theorem icsRange1600 : ∀ i, 641342 ≤ i → i < 641842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 641342 500 = true)

theorem icsRange1601 : ∀ i, 641842 ≤ i → i < 642342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 641842 500 = true)

theorem icsRange1602 : ∀ i, 642342 ≤ i → i < 642842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 642342 500 = true)

theorem icsRange1603 : ∀ i, 642842 ≤ i → i < 643342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 642842 500 = true)

theorem icsRange1604 : ∀ i, 643342 ≤ i → i < 643842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 643342 500 = true)

theorem icsRange1605 : ∀ i, 643842 ≤ i → i < 644342 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 643842 500 = true)

theorem icsRange1606 : ∀ i, 644342 ≤ i → i < 644842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 644342 500 = true)

theorem icsSpan225 : ∀ i, 639842 ≤ i → i < 644842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h640342 : i < 640342
  · exact icsRange1597 i (by omega) h640342
  by_cases h640842 : i < 640842
  · exact icsRange1598 i (by omega) h640842
  by_cases h641342 : i < 641342
  · exact icsRange1599 i (by omega) h641342
  by_cases h641842 : i < 641842
  · exact icsRange1600 i (by omega) h641842
  by_cases h642342 : i < 642342
  · exact icsRange1601 i (by omega) h642342
  by_cases h642842 : i < 642842
  · exact icsRange1602 i (by omega) h642842
  by_cases h643342 : i < 643342
  · exact icsRange1603 i (by omega) h643342
  by_cases h643842 : i < 643842
  · exact icsRange1604 i (by omega) h643842
  by_cases h644342 : i < 644342
  · exact icsRange1605 i (by omega) h644342
  exact icsRange1606 i (by omega) (by omega)

end Ant
