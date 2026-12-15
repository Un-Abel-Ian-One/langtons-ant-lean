import LplCerts.ImpCases.Data

/-! Node checks 879760–883759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2081 : ∀ i, 879760 ≤ i → i < 880260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 879760 500 = true)

theorem icsRange2082 : ∀ i, 880260 ≤ i → i < 880760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 880260 500 = true)

theorem icsRange2083 : ∀ i, 880760 ≤ i → i < 881260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 880760 500 = true)

theorem icsRange2084 : ∀ i, 881260 ≤ i → i < 881760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 881260 500 = true)

theorem icsRange2085 : ∀ i, 881760 ≤ i → i < 882260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 881760 500 = true)

theorem icsRange2086 : ∀ i, 882260 ≤ i → i < 882760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 882260 500 = true)

theorem icsRange2087 : ∀ i, 882760 ≤ i → i < 883260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 882760 500 = true)

theorem icsRange2088 : ∀ i, 883260 ≤ i → i < 883760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 883260 500 = true)

theorem icsSpan283 : ∀ i, 879760 ≤ i → i < 883760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h880260 : i < 880260
  · exact icsRange2081 i (by omega) h880260
  by_cases h880760 : i < 880760
  · exact icsRange2082 i (by omega) h880760
  by_cases h881260 : i < 881260
  · exact icsRange2083 i (by omega) h881260
  by_cases h881760 : i < 881760
  · exact icsRange2084 i (by omega) h881760
  by_cases h882260 : i < 882260
  · exact icsRange2085 i (by omega) h882260
  by_cases h882760 : i < 882760
  · exact icsRange2086 i (by omega) h882760
  by_cases h883260 : i < 883260
  · exact icsRange2087 i (by omega) h883260
  exact icsRange2088 i (by omega) (by omega)

end Ant
