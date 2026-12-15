import LplCerts.ImpCases.Data

/-! Node checks 195434–201933 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange656 : ∀ i, 195434 ≤ i → i < 195934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 195434 500 = true)

theorem icsRange657 : ∀ i, 195934 ≤ i → i < 196434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 195934 500 = true)

theorem icsRange658 : ∀ i, 196434 ≤ i → i < 196934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 196434 500 = true)

theorem icsRange659 : ∀ i, 196934 ≤ i → i < 197434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 196934 500 = true)

theorem icsRange660 : ∀ i, 197434 ≤ i → i < 197934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 197434 500 = true)

theorem icsRange661 : ∀ i, 197934 ≤ i → i < 198434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 197934 500 = true)

theorem icsRange662 : ∀ i, 198434 ≤ i → i < 198934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 198434 500 = true)

theorem icsRange663 : ∀ i, 198934 ≤ i → i < 199434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 198934 500 = true)

theorem icsRange664 : ∀ i, 199434 ≤ i → i < 199934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 199434 500 = true)

theorem icsRange665 : ∀ i, 199934 ≤ i → i < 200434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 199934 500 = true)

theorem icsRange666 : ∀ i, 200434 ≤ i → i < 200934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 200434 500 = true)

theorem icsRange667 : ∀ i, 200934 ≤ i → i < 201434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 200934 500 = true)

theorem icsRange668 : ∀ i, 201434 ≤ i → i < 201934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 201434 500 = true)

theorem icsSpan111 : ∀ i, 195434 ≤ i → i < 201934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h195934 : i < 195934
  · exact icsRange656 i (by omega) h195934
  by_cases h196434 : i < 196434
  · exact icsRange657 i (by omega) h196434
  by_cases h196934 : i < 196934
  · exact icsRange658 i (by omega) h196934
  by_cases h197434 : i < 197434
  · exact icsRange659 i (by omega) h197434
  by_cases h197934 : i < 197934
  · exact icsRange660 i (by omega) h197934
  by_cases h198434 : i < 198434
  · exact icsRange661 i (by omega) h198434
  by_cases h198934 : i < 198934
  · exact icsRange662 i (by omega) h198934
  by_cases h199434 : i < 199434
  · exact icsRange663 i (by omega) h199434
  by_cases h199934 : i < 199934
  · exact icsRange664 i (by omega) h199934
  by_cases h200434 : i < 200434
  · exact icsRange665 i (by omega) h200434
  by_cases h200934 : i < 200934
  · exact icsRange666 i (by omega) h200934
  by_cases h201434 : i < 201434
  · exact icsRange667 i (by omega) h201434
  exact icsRange668 i (by omega) (by omega)

end Ant
