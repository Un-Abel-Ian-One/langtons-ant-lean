import LplCerts.ImpCases.Data

/-! Node checks 102476–103532 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange430 : ∀ i, 102476 ≤ i → i < 102893 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 102476 417 = true)

theorem icsRange431 : ∀ i, 102893 ≤ i → i < 103304 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 102893 411 = true)

theorem icsRange432 : ∀ i, 103304 ≤ i → i < 103446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103304 142 = true)

theorem icsRange433 : ∀ i, 103446 ≤ i → i < 103513 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103446 67 = true)

theorem icsRange434 : ∀ i, 103513 ≤ i → i < 103533 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 103513 20 = true)

theorem icsSpan79 : ∀ i, 102476 ≤ i → i < 103533 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h102893 : i < 102893
  · exact icsRange430 i (by omega) h102893
  by_cases h103304 : i < 103304
  · exact icsRange431 i (by omega) h103304
  by_cases h103446 : i < 103446
  · exact icsRange432 i (by omega) h103446
  by_cases h103513 : i < 103513
  · exact icsRange433 i (by omega) h103513
  exact icsRange434 i (by omega) (by omega)

end Ant
