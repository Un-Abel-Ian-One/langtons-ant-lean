import LplCerts.ImpCases.Data

/-! Node checks 421–620 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange15 : ∀ i, 421 ≤ i → i < 447 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 421 26 = true)

theorem icsRange16 : ∀ i, 447 ≤ i → i < 469 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 447 22 = true)

theorem icsRange17 : ∀ i, 469 ≤ i → i < 502 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 469 33 = true)

theorem icsRange18 : ∀ i, 502 ≤ i → i < 559 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 502 57 = true)

theorem icsRange19 : ∀ i, 559 ≤ i → i < 621 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 559 62 = true)

theorem icsSpan3 : ∀ i, 421 ≤ i → i < 621 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h447 : i < 447
  · exact icsRange15 i (by omega) h447
  by_cases h469 : i < 469
  · exact icsRange16 i (by omega) h469
  by_cases h502 : i < 502
  · exact icsRange17 i (by omega) h502
  by_cases h559 : i < 559
  · exact icsRange18 i (by omega) h559
  exact icsRange19 i (by omega) (by omega)

end Ant
