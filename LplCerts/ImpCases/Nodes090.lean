import LplCerts.ImpCases.Data

/-! Node checks 130949–135448 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange504 : ∀ i, 130949 ≤ i → i < 131449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 130949 500 = true)

theorem icsRange505 : ∀ i, 131449 ≤ i → i < 131949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 131449 500 = true)

theorem icsRange506 : ∀ i, 131949 ≤ i → i < 132449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 131949 500 = true)

theorem icsRange507 : ∀ i, 132449 ≤ i → i < 132949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 132449 500 = true)

theorem icsRange508 : ∀ i, 132949 ≤ i → i < 133449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 132949 500 = true)

theorem icsRange509 : ∀ i, 133449 ≤ i → i < 133949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 133449 500 = true)

theorem icsRange510 : ∀ i, 133949 ≤ i → i < 134449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 133949 500 = true)

theorem icsRange511 : ∀ i, 134449 ≤ i → i < 134949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 134449 500 = true)

theorem icsRange512 : ∀ i, 134949 ≤ i → i < 135449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 134949 500 = true)

theorem icsSpan90 : ∀ i, 130949 ≤ i → i < 135449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h131449 : i < 131449
  · exact icsRange504 i (by omega) h131449
  by_cases h131949 : i < 131949
  · exact icsRange505 i (by omega) h131949
  by_cases h132449 : i < 132449
  · exact icsRange506 i (by omega) h132449
  by_cases h132949 : i < 132949
  · exact icsRange507 i (by omega) h132949
  by_cases h133449 : i < 133449
  · exact icsRange508 i (by omega) h133449
  by_cases h133949 : i < 133949
  · exact icsRange509 i (by omega) h133949
  by_cases h134449 : i < 134449
  · exact icsRange510 i (by omega) h134449
  by_cases h134949 : i < 134949
  · exact icsRange511 i (by omega) h134949
  exact icsRange512 i (by omega) (by omega)

end Ant
