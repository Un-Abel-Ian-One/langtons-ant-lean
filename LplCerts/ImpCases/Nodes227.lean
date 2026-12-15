import LplCerts.ImpCases.Data

/-! Node checks 648603–653602 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1615 : ∀ i, 648603 ≤ i → i < 649103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 648603 500 = true)

theorem icsRange1616 : ∀ i, 649103 ≤ i → i < 649603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 649103 500 = true)

theorem icsRange1617 : ∀ i, 649603 ≤ i → i < 650103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 649603 500 = true)

theorem icsRange1618 : ∀ i, 650103 ≤ i → i < 650603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 650103 500 = true)

theorem icsRange1619 : ∀ i, 650603 ≤ i → i < 651103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 650603 500 = true)

theorem icsRange1620 : ∀ i, 651103 ≤ i → i < 651603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 651103 500 = true)

theorem icsRange1621 : ∀ i, 651603 ≤ i → i < 652103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 651603 500 = true)

theorem icsRange1622 : ∀ i, 652103 ≤ i → i < 652603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 652103 500 = true)

theorem icsRange1623 : ∀ i, 652603 ≤ i → i < 653103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 652603 500 = true)

theorem icsRange1624 : ∀ i, 653103 ≤ i → i < 653603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 653103 500 = true)

theorem icsSpan227 : ∀ i, 648603 ≤ i → i < 653603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h649103 : i < 649103
  · exact icsRange1615 i (by omega) h649103
  by_cases h649603 : i < 649603
  · exact icsRange1616 i (by omega) h649603
  by_cases h650103 : i < 650103
  · exact icsRange1617 i (by omega) h650103
  by_cases h650603 : i < 650603
  · exact icsRange1618 i (by omega) h650603
  by_cases h651103 : i < 651103
  · exact icsRange1619 i (by omega) h651103
  by_cases h651603 : i < 651603
  · exact icsRange1620 i (by omega) h651603
  by_cases h652103 : i < 652103
  · exact icsRange1621 i (by omega) h652103
  by_cases h652603 : i < 652603
  · exact icsRange1622 i (by omega) h652603
  by_cases h653103 : i < 653103
  · exact icsRange1623 i (by omega) h653103
  exact icsRange1624 i (by omega) (by omega)

end Ant
