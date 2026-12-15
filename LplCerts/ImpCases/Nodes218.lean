import LplCerts.ImpCases.Data

/-! Node checks 613449–618948 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1540 : ∀ i, 613449 ≤ i → i < 613949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 613449 500 = true)

theorem icsRange1541 : ∀ i, 613949 ≤ i → i < 614449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 613949 500 = true)

theorem icsRange1542 : ∀ i, 614449 ≤ i → i < 614949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 614449 500 = true)

theorem icsRange1543 : ∀ i, 614949 ≤ i → i < 615449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 614949 500 = true)

theorem icsRange1544 : ∀ i, 615449 ≤ i → i < 615949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 615449 500 = true)

theorem icsRange1545 : ∀ i, 615949 ≤ i → i < 616449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 615949 500 = true)

theorem icsRange1546 : ∀ i, 616449 ≤ i → i < 616949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 616449 500 = true)

theorem icsRange1547 : ∀ i, 616949 ≤ i → i < 617449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 616949 500 = true)

theorem icsRange1548 : ∀ i, 617449 ≤ i → i < 617949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 617449 500 = true)

theorem icsRange1549 : ∀ i, 617949 ≤ i → i < 618449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 617949 500 = true)

theorem icsRange1550 : ∀ i, 618449 ≤ i → i < 618949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 618449 500 = true)

theorem icsSpan218 : ∀ i, 613449 ≤ i → i < 618949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h613949 : i < 613949
  · exact icsRange1540 i (by omega) h613949
  by_cases h614449 : i < 614449
  · exact icsRange1541 i (by omega) h614449
  by_cases h614949 : i < 614949
  · exact icsRange1542 i (by omega) h614949
  by_cases h615449 : i < 615449
  · exact icsRange1543 i (by omega) h615449
  by_cases h615949 : i < 615949
  · exact icsRange1544 i (by omega) h615949
  by_cases h616449 : i < 616449
  · exact icsRange1545 i (by omega) h616449
  by_cases h616949 : i < 616949
  · exact icsRange1546 i (by omega) h616949
  by_cases h617449 : i < 617449
  · exact icsRange1547 i (by omega) h617449
  by_cases h617949 : i < 617949
  · exact icsRange1548 i (by omega) h617949
  by_cases h618449 : i < 618449
  · exact icsRange1549 i (by omega) h618449
  exact icsRange1550 i (by omega) (by omega)

end Ant
