import LplCerts.ImpCases.Data

/-! Node checks 139895–141266 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange523 : ∀ i, 139895 ≤ i → i < 140060 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 139895 165 = true)

theorem icsRange524 : ∀ i, 140060 ≤ i → i < 140213 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 140060 153 = true)

theorem icsRange525 : ∀ i, 140213 ≤ i → i < 140250 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 140213 37 = true)

theorem icsRange526 : ∀ i, 140250 ≤ i → i < 140267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 140250 17 = true)

theorem icsRange527 : ∀ i, 140267 ≤ i → i < 140767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 140267 500 = true)

theorem icsRange528 : ∀ i, 140767 ≤ i → i < 141267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 140767 500 = true)

theorem icsSpan93 : ∀ i, 139895 ≤ i → i < 141267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h140060 : i < 140060
  · exact icsRange523 i (by omega) h140060
  by_cases h140213 : i < 140213
  · exact icsRange524 i (by omega) h140213
  by_cases h140250 : i < 140250
  · exact icsRange525 i (by omega) h140250
  by_cases h140267 : i < 140267
  · exact icsRange526 i (by omega) h140267
  by_cases h140767 : i < 140767
  · exact icsRange527 i (by omega) h140767
  exact icsRange528 i (by omega) (by omega)

end Ant
