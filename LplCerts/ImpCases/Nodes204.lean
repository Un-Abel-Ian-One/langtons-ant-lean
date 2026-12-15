import LplCerts.ImpCases.Data

/-! Node checks 557234–561233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1424 : ∀ i, 557234 ≤ i → i < 557734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 557234 500 = true)

theorem icsRange1425 : ∀ i, 557734 ≤ i → i < 558234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 557734 500 = true)

theorem icsRange1426 : ∀ i, 558234 ≤ i → i < 558734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 558234 500 = true)

theorem icsRange1427 : ∀ i, 558734 ≤ i → i < 559234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 558734 500 = true)

theorem icsRange1428 : ∀ i, 559234 ≤ i → i < 559734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 559234 500 = true)

theorem icsRange1429 : ∀ i, 559734 ≤ i → i < 560234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 559734 500 = true)

theorem icsRange1430 : ∀ i, 560234 ≤ i → i < 560734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 560234 500 = true)

theorem icsRange1431 : ∀ i, 560734 ≤ i → i < 561234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 560734 500 = true)

theorem icsSpan204 : ∀ i, 557234 ≤ i → i < 561234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h557734 : i < 557734
  · exact icsRange1424 i (by omega) h557734
  by_cases h558234 : i < 558234
  · exact icsRange1425 i (by omega) h558234
  by_cases h558734 : i < 558734
  · exact icsRange1426 i (by omega) h558734
  by_cases h559234 : i < 559234
  · exact icsRange1427 i (by omega) h559234
  by_cases h559734 : i < 559734
  · exact icsRange1428 i (by omega) h559734
  by_cases h560234 : i < 560234
  · exact icsRange1429 i (by omega) h560234
  by_cases h560734 : i < 560734
  · exact icsRange1430 i (by omega) h560734
  exact icsRange1431 i (by omega) (by omega)

end Ant
