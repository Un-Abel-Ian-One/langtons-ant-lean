import LplCerts.ImpCases.Data

/-! Node checks 256726–261225 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange794 : ∀ i, 256726 ≤ i → i < 257226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 256726 500 = true)

theorem icsRange795 : ∀ i, 257226 ≤ i → i < 257726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 257226 500 = true)

theorem icsRange796 : ∀ i, 257726 ≤ i → i < 258226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 257726 500 = true)

theorem icsRange797 : ∀ i, 258226 ≤ i → i < 258726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 258226 500 = true)

theorem icsRange798 : ∀ i, 258726 ≤ i → i < 259226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 258726 500 = true)

theorem icsRange799 : ∀ i, 259226 ≤ i → i < 259726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 259226 500 = true)

theorem icsRange800 : ∀ i, 259726 ≤ i → i < 260226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 259726 500 = true)

theorem icsRange801 : ∀ i, 260226 ≤ i → i < 260726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 260226 500 = true)

theorem icsRange802 : ∀ i, 260726 ≤ i → i < 261226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 260726 500 = true)

theorem icsSpan129 : ∀ i, 256726 ≤ i → i < 261226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h257226 : i < 257226
  · exact icsRange794 i (by omega) h257226
  by_cases h257726 : i < 257726
  · exact icsRange795 i (by omega) h257726
  by_cases h258226 : i < 258226
  · exact icsRange796 i (by omega) h258226
  by_cases h258726 : i < 258726
  · exact icsRange797 i (by omega) h258726
  by_cases h259226 : i < 259226
  · exact icsRange798 i (by omega) h259226
  by_cases h259726 : i < 259726
  · exact icsRange799 i (by omega) h259726
  by_cases h260226 : i < 260226
  · exact icsRange800 i (by omega) h260226
  by_cases h260726 : i < 260726
  · exact icsRange801 i (by omega) h260726
  exact icsRange802 i (by omega) (by omega)

end Ant
