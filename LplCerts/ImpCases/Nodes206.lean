import LplCerts.ImpCases.Data

/-! Node checks 565634–570133 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1441 : ∀ i, 565634 ≤ i → i < 566134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 565634 500 = true)

theorem icsRange1442 : ∀ i, 566134 ≤ i → i < 566634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 566134 500 = true)

theorem icsRange1443 : ∀ i, 566634 ≤ i → i < 567134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 566634 500 = true)

theorem icsRange1444 : ∀ i, 567134 ≤ i → i < 567634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 567134 500 = true)

theorem icsRange1445 : ∀ i, 567634 ≤ i → i < 568134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 567634 500 = true)

theorem icsRange1446 : ∀ i, 568134 ≤ i → i < 568634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 568134 500 = true)

theorem icsRange1447 : ∀ i, 568634 ≤ i → i < 569134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 568634 500 = true)

theorem icsRange1448 : ∀ i, 569134 ≤ i → i < 569634 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 569134 500 = true)

theorem icsRange1449 : ∀ i, 569634 ≤ i → i < 570134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 569634 500 = true)

theorem icsSpan206 : ∀ i, 565634 ≤ i → i < 570134 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h566134 : i < 566134
  · exact icsRange1441 i (by omega) h566134
  by_cases h566634 : i < 566634
  · exact icsRange1442 i (by omega) h566634
  by_cases h567134 : i < 567134
  · exact icsRange1443 i (by omega) h567134
  by_cases h567634 : i < 567634
  · exact icsRange1444 i (by omega) h567634
  by_cases h568134 : i < 568134
  · exact icsRange1445 i (by omega) h568134
  by_cases h568634 : i < 568634
  · exact icsRange1446 i (by omega) h568634
  by_cases h569134 : i < 569134
  · exact icsRange1447 i (by omega) h569134
  by_cases h569634 : i < 569634
  · exact icsRange1448 i (by omega) h569634
  exact icsRange1449 i (by omega) (by omega)

end Ant
