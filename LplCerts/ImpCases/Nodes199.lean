import LplCerts.ImpCases.Data

/-! Node checks 535946–539945 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1381 : ∀ i, 535946 ≤ i → i < 536446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 535946 500 = true)

theorem icsRange1382 : ∀ i, 536446 ≤ i → i < 536946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 536446 500 = true)

theorem icsRange1383 : ∀ i, 536946 ≤ i → i < 537446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 536946 500 = true)

theorem icsRange1384 : ∀ i, 537446 ≤ i → i < 537946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 537446 500 = true)

theorem icsRange1385 : ∀ i, 537946 ≤ i → i < 538446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 537946 500 = true)

theorem icsRange1386 : ∀ i, 538446 ≤ i → i < 538946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 538446 500 = true)

theorem icsRange1387 : ∀ i, 538946 ≤ i → i < 539446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 538946 500 = true)

theorem icsRange1388 : ∀ i, 539446 ≤ i → i < 539946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 539446 500 = true)

theorem icsSpan199 : ∀ i, 535946 ≤ i → i < 539946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h536446 : i < 536446
  · exact icsRange1381 i (by omega) h536446
  by_cases h536946 : i < 536946
  · exact icsRange1382 i (by omega) h536946
  by_cases h537446 : i < 537446
  · exact icsRange1383 i (by omega) h537446
  by_cases h537946 : i < 537946
  · exact icsRange1384 i (by omega) h537946
  by_cases h538446 : i < 538446
  · exact icsRange1385 i (by omega) h538446
  by_cases h538946 : i < 538946
  · exact icsRange1386 i (by omega) h538946
  by_cases h539446 : i < 539446
  · exact icsRange1387 i (by omega) h539446
  exact icsRange1388 i (by omega) (by omega)

end Ant
