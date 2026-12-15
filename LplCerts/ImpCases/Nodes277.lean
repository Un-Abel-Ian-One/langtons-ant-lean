import LplCerts.ImpCases.Data

/-! Node checks 855760–859759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2033 : ∀ i, 855760 ≤ i → i < 856260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 855760 500 = true)

theorem icsRange2034 : ∀ i, 856260 ≤ i → i < 856760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 856260 500 = true)

theorem icsRange2035 : ∀ i, 856760 ≤ i → i < 857260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 856760 500 = true)

theorem icsRange2036 : ∀ i, 857260 ≤ i → i < 857760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 857260 500 = true)

theorem icsRange2037 : ∀ i, 857760 ≤ i → i < 858260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 857760 500 = true)

theorem icsRange2038 : ∀ i, 858260 ≤ i → i < 858760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 858260 500 = true)

theorem icsRange2039 : ∀ i, 858760 ≤ i → i < 859260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 858760 500 = true)

theorem icsRange2040 : ∀ i, 859260 ≤ i → i < 859760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 859260 500 = true)

theorem icsSpan277 : ∀ i, 855760 ≤ i → i < 859760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h856260 : i < 856260
  · exact icsRange2033 i (by omega) h856260
  by_cases h856760 : i < 856760
  · exact icsRange2034 i (by omega) h856760
  by_cases h857260 : i < 857260
  · exact icsRange2035 i (by omega) h857260
  by_cases h857760 : i < 857760
  · exact icsRange2036 i (by omega) h857760
  by_cases h858260 : i < 858260
  · exact icsRange2037 i (by omega) h858260
  by_cases h858760 : i < 858760
  · exact icsRange2038 i (by omega) h858760
  by_cases h859260 : i < 859260
  · exact icsRange2039 i (by omega) h859260
  exact icsRange2040 i (by omega) (by omega)

end Ant
