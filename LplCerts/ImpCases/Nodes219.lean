import LplCerts.ImpCases.Data

/-! Node checks 618949–622386 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1551 : ∀ i, 618949 ≤ i → i < 619449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 618949 500 = true)

theorem icsRange1552 : ∀ i, 619449 ≤ i → i < 619949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 619449 500 = true)

theorem icsRange1553 : ∀ i, 619949 ≤ i → i < 620449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 619949 500 = true)

theorem icsRange1554 : ∀ i, 620449 ≤ i → i < 620949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 620449 500 = true)

theorem icsRange1555 : ∀ i, 620949 ≤ i → i < 621449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 620949 500 = true)

theorem icsRange1556 : ∀ i, 621449 ≤ i → i < 621949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 621449 500 = true)

theorem icsRange1557 : ∀ i, 621949 ≤ i → i < 622387 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 621949 438 = true)

theorem icsSpan219 : ∀ i, 618949 ≤ i → i < 622387 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h619449 : i < 619449
  · exact icsRange1551 i (by omega) h619449
  by_cases h619949 : i < 619949
  · exact icsRange1552 i (by omega) h619949
  by_cases h620449 : i < 620449
  · exact icsRange1553 i (by omega) h620449
  by_cases h620949 : i < 620949
  · exact icsRange1554 i (by omega) h620949
  by_cases h621449 : i < 621449
  · exact icsRange1555 i (by omega) h621449
  by_cases h621949 : i < 621949
  · exact icsRange1556 i (by omega) h621949
  exact icsRange1557 i (by omega) (by omega)

end Ant
