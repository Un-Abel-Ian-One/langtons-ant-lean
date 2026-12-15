import LplCerts.ImpCases.Data

/-! Node checks 867760–871759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2057 : ∀ i, 867760 ≤ i → i < 868260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 867760 500 = true)

theorem icsRange2058 : ∀ i, 868260 ≤ i → i < 868760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 868260 500 = true)

theorem icsRange2059 : ∀ i, 868760 ≤ i → i < 869260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 868760 500 = true)

theorem icsRange2060 : ∀ i, 869260 ≤ i → i < 869760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 869260 500 = true)

theorem icsRange2061 : ∀ i, 869760 ≤ i → i < 870260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 869760 500 = true)

theorem icsRange2062 : ∀ i, 870260 ≤ i → i < 870760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 870260 500 = true)

theorem icsRange2063 : ∀ i, 870760 ≤ i → i < 871260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 870760 500 = true)

theorem icsRange2064 : ∀ i, 871260 ≤ i → i < 871760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 871260 500 = true)

theorem icsSpan280 : ∀ i, 867760 ≤ i → i < 871760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h868260 : i < 868260
  · exact icsRange2057 i (by omega) h868260
  by_cases h868760 : i < 868760
  · exact icsRange2058 i (by omega) h868760
  by_cases h869260 : i < 869260
  · exact icsRange2059 i (by omega) h869260
  by_cases h869760 : i < 869760
  · exact icsRange2060 i (by omega) h869760
  by_cases h870260 : i < 870260
  · exact icsRange2061 i (by omega) h870260
  by_cases h870760 : i < 870760
  · exact icsRange2062 i (by omega) h870760
  by_cases h871260 : i < 871260
  · exact icsRange2063 i (by omega) h871260
  exact icsRange2064 i (by omega) (by omega)

end Ant
