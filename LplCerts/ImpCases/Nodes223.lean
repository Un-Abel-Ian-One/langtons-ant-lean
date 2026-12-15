import LplCerts.ImpCases.Data

/-! Node checks 633562–637561 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1583 : ∀ i, 633562 ≤ i → i < 634062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 633562 500 = true)

theorem icsRange1584 : ∀ i, 634062 ≤ i → i < 634562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 634062 500 = true)

theorem icsRange1585 : ∀ i, 634562 ≤ i → i < 635062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 634562 500 = true)

theorem icsRange1586 : ∀ i, 635062 ≤ i → i < 635562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 635062 500 = true)

theorem icsRange1587 : ∀ i, 635562 ≤ i → i < 636062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 635562 500 = true)

theorem icsRange1588 : ∀ i, 636062 ≤ i → i < 636562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 636062 500 = true)

theorem icsRange1589 : ∀ i, 636562 ≤ i → i < 637062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 636562 500 = true)

theorem icsRange1590 : ∀ i, 637062 ≤ i → i < 637562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 637062 500 = true)

theorem icsSpan223 : ∀ i, 633562 ≤ i → i < 637562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h634062 : i < 634062
  · exact icsRange1583 i (by omega) h634062
  by_cases h634562 : i < 634562
  · exact icsRange1584 i (by omega) h634562
  by_cases h635062 : i < 635062
  · exact icsRange1585 i (by omega) h635062
  by_cases h635562 : i < 635562
  · exact icsRange1586 i (by omega) h635562
  by_cases h636062 : i < 636062
  · exact icsRange1587 i (by omega) h636062
  by_cases h636562 : i < 636562
  · exact icsRange1588 i (by omega) h636562
  by_cases h637062 : i < 637062
  · exact icsRange1589 i (by omega) h637062
  exact icsRange1590 i (by omega) (by omega)

end Ant
