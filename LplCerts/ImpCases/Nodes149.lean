import LplCerts.ImpCases.Data

/-! Node checks 329359–333858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange952 : ∀ i, 329359 ≤ i → i < 329859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 329359 500 = true)

theorem icsRange953 : ∀ i, 329859 ≤ i → i < 330359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 329859 500 = true)

theorem icsRange954 : ∀ i, 330359 ≤ i → i < 330859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 330359 500 = true)

theorem icsRange955 : ∀ i, 330859 ≤ i → i < 331359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 330859 500 = true)

theorem icsRange956 : ∀ i, 331359 ≤ i → i < 331859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 331359 500 = true)

theorem icsRange957 : ∀ i, 331859 ≤ i → i < 332359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 331859 500 = true)

theorem icsRange958 : ∀ i, 332359 ≤ i → i < 332859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 332359 500 = true)

theorem icsRange959 : ∀ i, 332859 ≤ i → i < 333359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 332859 500 = true)

theorem icsRange960 : ∀ i, 333359 ≤ i → i < 333859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 333359 500 = true)

theorem icsSpan149 : ∀ i, 329359 ≤ i → i < 333859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h329859 : i < 329859
  · exact icsRange952 i (by omega) h329859
  by_cases h330359 : i < 330359
  · exact icsRange953 i (by omega) h330359
  by_cases h330859 : i < 330859
  · exact icsRange954 i (by omega) h330859
  by_cases h331359 : i < 331359
  · exact icsRange955 i (by omega) h331359
  by_cases h331859 : i < 331859
  · exact icsRange956 i (by omega) h331859
  by_cases h332359 : i < 332359
  · exact icsRange957 i (by omega) h332359
  by_cases h332859 : i < 332859
  · exact icsRange958 i (by omega) h332859
  by_cases h333359 : i < 333359
  · exact icsRange959 i (by omega) h333359
  exact icsRange960 i (by omega) (by omega)

end Ant
