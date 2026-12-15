import LplCerts.ImpCases.Data

/-! Node checks 625958–629957 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1567 : ∀ i, 625958 ≤ i → i < 626458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 625958 500 = true)

theorem icsRange1568 : ∀ i, 626458 ≤ i → i < 626958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 626458 500 = true)

theorem icsRange1569 : ∀ i, 626958 ≤ i → i < 627458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 626958 500 = true)

theorem icsRange1570 : ∀ i, 627458 ≤ i → i < 627958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 627458 500 = true)

theorem icsRange1571 : ∀ i, 627958 ≤ i → i < 628458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 627958 500 = true)

theorem icsRange1572 : ∀ i, 628458 ≤ i → i < 628958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 628458 500 = true)

theorem icsRange1573 : ∀ i, 628958 ≤ i → i < 629458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 628958 500 = true)

theorem icsRange1574 : ∀ i, 629458 ≤ i → i < 629958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 629458 500 = true)

theorem icsSpan221 : ∀ i, 625958 ≤ i → i < 629958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h626458 : i < 626458
  · exact icsRange1567 i (by omega) h626458
  by_cases h626958 : i < 626958
  · exact icsRange1568 i (by omega) h626958
  by_cases h627458 : i < 627458
  · exact icsRange1569 i (by omega) h627458
  by_cases h627958 : i < 627958
  · exact icsRange1570 i (by omega) h627958
  by_cases h628458 : i < 628458
  · exact icsRange1571 i (by omega) h628458
  by_cases h628958 : i < 628958
  · exact icsRange1572 i (by omega) h628958
  by_cases h629458 : i < 629458
  · exact icsRange1573 i (by omega) h629458
  exact icsRange1574 i (by omega) (by omega)

end Ant
