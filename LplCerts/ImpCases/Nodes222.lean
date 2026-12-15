import LplCerts.ImpCases.Data

/-! Node checks 629958–633561 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1575 : ∀ i, 629958 ≤ i → i < 630458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 629958 500 = true)

theorem icsRange1576 : ∀ i, 630458 ≤ i → i < 630958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 630458 500 = true)

theorem icsRange1577 : ∀ i, 630958 ≤ i → i < 631062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 630958 104 = true)

theorem icsRange1578 : ∀ i, 631062 ≤ i → i < 631562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 631062 500 = true)

theorem icsRange1579 : ∀ i, 631562 ≤ i → i < 632062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 631562 500 = true)

theorem icsRange1580 : ∀ i, 632062 ≤ i → i < 632562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 632062 500 = true)

theorem icsRange1581 : ∀ i, 632562 ≤ i → i < 633062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 632562 500 = true)

theorem icsRange1582 : ∀ i, 633062 ≤ i → i < 633562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 633062 500 = true)

theorem icsSpan222 : ∀ i, 629958 ≤ i → i < 633562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h630458 : i < 630458
  · exact icsRange1575 i (by omega) h630458
  by_cases h630958 : i < 630958
  · exact icsRange1576 i (by omega) h630958
  by_cases h631062 : i < 631062
  · exact icsRange1577 i (by omega) h631062
  by_cases h631562 : i < 631562
  · exact icsRange1578 i (by omega) h631562
  by_cases h632062 : i < 632062
  · exact icsRange1579 i (by omega) h632062
  by_cases h632562 : i < 632562
  · exact icsRange1580 i (by omega) h632562
  by_cases h633062 : i < 633062
  · exact icsRange1581 i (by omega) h633062
  exact icsRange1582 i (by omega) (by omega)

end Ant
