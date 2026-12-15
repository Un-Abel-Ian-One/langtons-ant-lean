import LplCerts.ImpCases.Data

/-! Node checks 124119–126554 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange485 : ∀ i, 124119 ≤ i → i < 124619 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 124119 500 = true)

theorem icsRange486 : ∀ i, 124619 ≤ i → i < 125055 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 124619 436 = true)

theorem icsRange487 : ∀ i, 125055 ≤ i → i < 125555 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 125055 500 = true)

theorem icsRange488 : ∀ i, 125555 ≤ i → i < 126055 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 125555 500 = true)

theorem icsRange489 : ∀ i, 126055 ≤ i → i < 126555 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 126055 500 = true)

theorem icsSpan87 : ∀ i, 124119 ≤ i → i < 126555 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h124619 : i < 124619
  · exact icsRange485 i (by omega) h124619
  by_cases h125055 : i < 125055
  · exact icsRange486 i (by omega) h125055
  by_cases h125555 : i < 125555
  · exact icsRange487 i (by omega) h125555
  by_cases h126055 : i < 126055
  · exact icsRange488 i (by omega) h126055
  exact icsRange489 i (by omega) (by omega)

end Ant
