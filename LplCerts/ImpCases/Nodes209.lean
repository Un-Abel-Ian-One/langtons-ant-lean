import LplCerts.ImpCases.Data

/-! Node checks 578529–582528 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1467 : ∀ i, 578529 ≤ i → i < 579029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 578529 500 = true)

theorem icsRange1468 : ∀ i, 579029 ≤ i → i < 579529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 579029 500 = true)

theorem icsRange1469 : ∀ i, 579529 ≤ i → i < 580029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 579529 500 = true)

theorem icsRange1470 : ∀ i, 580029 ≤ i → i < 580529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 580029 500 = true)

theorem icsRange1471 : ∀ i, 580529 ≤ i → i < 581029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 580529 500 = true)

theorem icsRange1472 : ∀ i, 581029 ≤ i → i < 581529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 581029 500 = true)

theorem icsRange1473 : ∀ i, 581529 ≤ i → i < 582029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 581529 500 = true)

theorem icsRange1474 : ∀ i, 582029 ≤ i → i < 582529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 582029 500 = true)

theorem icsSpan209 : ∀ i, 578529 ≤ i → i < 582529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h579029 : i < 579029
  · exact icsRange1467 i (by omega) h579029
  by_cases h579529 : i < 579529
  · exact icsRange1468 i (by omega) h579529
  by_cases h580029 : i < 580029
  · exact icsRange1469 i (by omega) h580029
  by_cases h580529 : i < 580529
  · exact icsRange1470 i (by omega) h580529
  by_cases h581029 : i < 581029
  · exact icsRange1471 i (by omega) h581029
  by_cases h581529 : i < 581529
  · exact icsRange1472 i (by omega) h581529
  by_cases h582029 : i < 582029
  · exact icsRange1473 i (by omega) h582029
  exact icsRange1474 i (by omega) (by omega)

end Ant
