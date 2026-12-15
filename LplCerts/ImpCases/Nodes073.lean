import LplCerts.ImpCases.Data

/-! Node checks 88468–90898 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange394 : ∀ i, 88468 ≤ i → i < 88901 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 88468 433 = true)

theorem icsRange395 : ∀ i, 88901 ≤ i → i < 89399 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 88901 498 = true)

theorem icsRange396 : ∀ i, 89399 ≤ i → i < 89899 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 89399 500 = true)

theorem icsRange397 : ∀ i, 89899 ≤ i → i < 90399 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 89899 500 = true)

theorem icsRange398 : ∀ i, 90399 ≤ i → i < 90899 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 90399 500 = true)

theorem icsSpan73 : ∀ i, 88468 ≤ i → i < 90899 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h88901 : i < 88901
  · exact icsRange394 i (by omega) h88901
  by_cases h89399 : i < 89399
  · exact icsRange395 i (by omega) h89399
  by_cases h89899 : i < 89899
  · exact icsRange396 i (by omega) h89899
  by_cases h90399 : i < 90399
  · exact icsRange397 i (by omega) h90399
  exact icsRange398 i (by omega) (by omega)

end Ant
