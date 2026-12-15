import LplCerts.ImpCases.Data

/-! Node checks 653603–656380 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1625 : ∀ i, 653603 ≤ i → i < 654103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 653603 500 = true)

theorem icsRange1626 : ∀ i, 654103 ≤ i → i < 654603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 654103 500 = true)

theorem icsRange1627 : ∀ i, 654603 ≤ i → i < 655103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 654603 500 = true)

theorem icsRange1628 : ∀ i, 655103 ≤ i → i < 655603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 655103 500 = true)

theorem icsRange1629 : ∀ i, 655603 ≤ i → i < 656103 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 655603 500 = true)

theorem icsRange1630 : ∀ i, 656103 ≤ i → i < 656381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 656103 278 = true)

theorem icsSpan228 : ∀ i, 653603 ≤ i → i < 656381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h654103 : i < 654103
  · exact icsRange1625 i (by omega) h654103
  by_cases h654603 : i < 654603
  · exact icsRange1626 i (by omega) h654603
  by_cases h655103 : i < 655103
  · exact icsRange1627 i (by omega) h655103
  by_cases h655603 : i < 655603
  · exact icsRange1628 i (by omega) h655603
  by_cases h656103 : i < 656103
  · exact icsRange1629 i (by omega) h656103
  exact icsRange1630 i (by omega) (by omega)

end Ant
