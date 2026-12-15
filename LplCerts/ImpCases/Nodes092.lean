import LplCerts.ImpCases.Data

/-! Node checks 137949–139894 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange518 : ∀ i, 137949 ≤ i → i < 138449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 137949 500 = true)

theorem icsRange519 : ∀ i, 138449 ≤ i → i < 138949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 138449 500 = true)

theorem icsRange520 : ∀ i, 138949 ≤ i → i < 139259 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 138949 310 = true)

theorem icsRange521 : ∀ i, 139259 ≤ i → i < 139617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 139259 358 = true)

theorem icsRange522 : ∀ i, 139617 ≤ i → i < 139895 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 139617 278 = true)

theorem icsSpan92 : ∀ i, 137949 ≤ i → i < 139895 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h138449 : i < 138449
  · exact icsRange518 i (by omega) h138449
  by_cases h138949 : i < 138949
  · exact icsRange519 i (by omega) h138949
  by_cases h139259 : i < 139259
  · exact icsRange520 i (by omega) h139259
  by_cases h139617 : i < 139617
  · exact icsRange521 i (by omega) h139617
  exact icsRange522 i (by omega) (by omega)

end Ant
