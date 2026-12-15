import LplCerts.ImpCases.Data

/-! Node checks 610323–613448 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1533 : ∀ i, 610323 ≤ i → i < 610823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 610323 500 = true)

theorem icsRange1534 : ∀ i, 610823 ≤ i → i < 611323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 610823 500 = true)

theorem icsRange1535 : ∀ i, 611323 ≤ i → i < 611823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 611323 500 = true)

theorem icsRange1536 : ∀ i, 611823 ≤ i → i < 612323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 611823 500 = true)

theorem icsRange1537 : ∀ i, 612323 ≤ i → i < 612823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 612323 500 = true)

theorem icsRange1538 : ∀ i, 612823 ≤ i → i < 613190 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 612823 367 = true)

theorem icsRange1539 : ∀ i, 613190 ≤ i → i < 613449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 613190 259 = true)

theorem icsSpan217 : ∀ i, 610323 ≤ i → i < 613449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h610823 : i < 610823
  · exact icsRange1533 i (by omega) h610823
  by_cases h611323 : i < 611323
  · exact icsRange1534 i (by omega) h611323
  by_cases h611823 : i < 611823
  · exact icsRange1535 i (by omega) h611823
  by_cases h612323 : i < 612323
  · exact icsRange1536 i (by omega) h612323
  by_cases h612823 : i < 612823
  · exact icsRange1537 i (by omega) h612823
  by_cases h613190 : i < 613190
  · exact icsRange1538 i (by omega) h613190
  exact icsRange1539 i (by omega) (by omega)

end Ant
