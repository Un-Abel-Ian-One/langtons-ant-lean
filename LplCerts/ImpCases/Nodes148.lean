import LplCerts.ImpCases.Data

/-! Node checks 324359–329358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange942 : ∀ i, 324359 ≤ i → i < 324859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 324359 500 = true)

theorem icsRange943 : ∀ i, 324859 ≤ i → i < 325359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 324859 500 = true)

theorem icsRange944 : ∀ i, 325359 ≤ i → i < 325859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 325359 500 = true)

theorem icsRange945 : ∀ i, 325859 ≤ i → i < 326359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 325859 500 = true)

theorem icsRange946 : ∀ i, 326359 ≤ i → i < 326859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 326359 500 = true)

theorem icsRange947 : ∀ i, 326859 ≤ i → i < 327359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 326859 500 = true)

theorem icsRange948 : ∀ i, 327359 ≤ i → i < 327859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 327359 500 = true)

theorem icsRange949 : ∀ i, 327859 ≤ i → i < 328359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 327859 500 = true)

theorem icsRange950 : ∀ i, 328359 ≤ i → i < 328859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 328359 500 = true)

theorem icsRange951 : ∀ i, 328859 ≤ i → i < 329359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 328859 500 = true)

theorem icsSpan148 : ∀ i, 324359 ≤ i → i < 329359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h324859 : i < 324859
  · exact icsRange942 i (by omega) h324859
  by_cases h325359 : i < 325359
  · exact icsRange943 i (by omega) h325359
  by_cases h325859 : i < 325859
  · exact icsRange944 i (by omega) h325859
  by_cases h326359 : i < 326359
  · exact icsRange945 i (by omega) h326359
  by_cases h326859 : i < 326859
  · exact icsRange946 i (by omega) h326859
  by_cases h327359 : i < 327359
  · exact icsRange947 i (by omega) h327359
  by_cases h327859 : i < 327859
  · exact icsRange948 i (by omega) h327859
  by_cases h328359 : i < 328359
  · exact icsRange949 i (by omega) h328359
  by_cases h328859 : i < 328859
  · exact icsRange950 i (by omega) h328859
  exact icsRange951 i (by omega) (by omega)

end Ant
