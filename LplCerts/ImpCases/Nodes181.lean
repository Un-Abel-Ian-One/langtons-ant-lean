import LplCerts.ImpCases.Data

/-! Node checks 456501–461000 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1221 : ∀ i, 456501 ≤ i → i < 457001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 456501 500 = true)

theorem icsRange1222 : ∀ i, 457001 ≤ i → i < 457501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 457001 500 = true)

theorem icsRange1223 : ∀ i, 457501 ≤ i → i < 458001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 457501 500 = true)

theorem icsRange1224 : ∀ i, 458001 ≤ i → i < 458501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 458001 500 = true)

theorem icsRange1225 : ∀ i, 458501 ≤ i → i < 459001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 458501 500 = true)

theorem icsRange1226 : ∀ i, 459001 ≤ i → i < 459501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 459001 500 = true)

theorem icsRange1227 : ∀ i, 459501 ≤ i → i < 460001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 459501 500 = true)

theorem icsRange1228 : ∀ i, 460001 ≤ i → i < 460501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 460001 500 = true)

theorem icsRange1229 : ∀ i, 460501 ≤ i → i < 461001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 460501 500 = true)

theorem icsSpan181 : ∀ i, 456501 ≤ i → i < 461001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h457001 : i < 457001
  · exact icsRange1221 i (by omega) h457001
  by_cases h457501 : i < 457501
  · exact icsRange1222 i (by omega) h457501
  by_cases h458001 : i < 458001
  · exact icsRange1223 i (by omega) h458001
  by_cases h458501 : i < 458501
  · exact icsRange1224 i (by omega) h458501
  by_cases h459001 : i < 459001
  · exact icsRange1225 i (by omega) h459001
  by_cases h459501 : i < 459501
  · exact icsRange1226 i (by omega) h459501
  by_cases h460001 : i < 460001
  · exact icsRange1227 i (by omega) h460001
  by_cases h460501 : i < 460501
  · exact icsRange1228 i (by omega) h460501
  exact icsRange1229 i (by omega) (by omega)

end Ant
