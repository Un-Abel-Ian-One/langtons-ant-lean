import LplCerts.ImpCases.Data

/-! Node checks 5799–5958 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange85 : ∀ i, 5799 ≤ i → i < 5816 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5799 17 = true)

theorem icsRange86 : ∀ i, 5816 ≤ i → i < 5843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5816 27 = true)

theorem icsRange87 : ∀ i, 5843 ≤ i → i < 5860 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5843 17 = true)

theorem icsRange88 : ∀ i, 5860 ≤ i → i < 5874 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5860 14 = true)

theorem icsRange89 : ∀ i, 5874 ≤ i → i < 5959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5874 85 = true)

theorem icsSpan17 : ∀ i, 5799 ≤ i → i < 5959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h5816 : i < 5816
  · exact icsRange85 i (by omega) h5816
  by_cases h5843 : i < 5843
  · exact icsRange86 i (by omega) h5843
  by_cases h5860 : i < 5860
  · exact icsRange87 i (by omega) h5860
  by_cases h5874 : i < 5874
  · exact icsRange88 i (by omega) h5874
  exact icsRange89 i (by omega) (by omega)

end Ant
