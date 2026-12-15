import LplCerts.ImpCases.Data

/-! Node checks 396984–401555 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1098 : ∀ i, 396984 ≤ i → i < 397056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 396984 72 = true)

theorem icsRange1099 : ∀ i, 397056 ≤ i → i < 397556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 397056 500 = true)

theorem icsRange1100 : ∀ i, 397556 ≤ i → i < 398056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 397556 500 = true)

theorem icsRange1101 : ∀ i, 398056 ≤ i → i < 398556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 398056 500 = true)

theorem icsRange1102 : ∀ i, 398556 ≤ i → i < 399056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 398556 500 = true)

theorem icsRange1103 : ∀ i, 399056 ≤ i → i < 399556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 399056 500 = true)

theorem icsRange1104 : ∀ i, 399556 ≤ i → i < 400056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 399556 500 = true)

theorem icsRange1105 : ∀ i, 400056 ≤ i → i < 400556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 400056 500 = true)

theorem icsRange1106 : ∀ i, 400556 ≤ i → i < 401056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 400556 500 = true)

theorem icsRange1107 : ∀ i, 401056 ≤ i → i < 401556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 401056 500 = true)

theorem icsSpan167 : ∀ i, 396984 ≤ i → i < 401556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h397056 : i < 397056
  · exact icsRange1098 i (by omega) h397056
  by_cases h397556 : i < 397556
  · exact icsRange1099 i (by omega) h397556
  by_cases h398056 : i < 398056
  · exact icsRange1100 i (by omega) h398056
  by_cases h398556 : i < 398556
  · exact icsRange1101 i (by omega) h398556
  by_cases h399056 : i < 399056
  · exact icsRange1102 i (by omega) h399056
  by_cases h399556 : i < 399556
  · exact icsRange1103 i (by omega) h399556
  by_cases h400056 : i < 400056
  · exact icsRange1104 i (by omega) h400056
  by_cases h400556 : i < 400556
  · exact icsRange1105 i (by omega) h400556
  by_cases h401056 : i < 401056
  · exact icsRange1106 i (by omega) h401056
  exact icsRange1107 i (by omega) (by omega)

end Ant
