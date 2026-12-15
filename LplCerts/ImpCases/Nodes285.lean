import LplCerts.ImpCases.Data

/-! Node checks 887260–890759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2096 : ∀ i, 887260 ≤ i → i < 887760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 887260 500 = true)

theorem icsRange2097 : ∀ i, 887760 ≤ i → i < 888260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 887760 500 = true)

theorem icsRange2098 : ∀ i, 888260 ≤ i → i < 888760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 888260 500 = true)

theorem icsRange2099 : ∀ i, 888760 ≤ i → i < 889260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 888760 500 = true)

theorem icsRange2100 : ∀ i, 889260 ≤ i → i < 889760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 889260 500 = true)

theorem icsRange2101 : ∀ i, 889760 ≤ i → i < 890260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 889760 500 = true)

theorem icsRange2102 : ∀ i, 890260 ≤ i → i < 890760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 890260 500 = true)

theorem icsSpan285 : ∀ i, 887260 ≤ i → i < 890760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h887760 : i < 887760
  · exact icsRange2096 i (by omega) h887760
  by_cases h888260 : i < 888260
  · exact icsRange2097 i (by omega) h888260
  by_cases h888760 : i < 888760
  · exact icsRange2098 i (by omega) h888760
  by_cases h889260 : i < 889260
  · exact icsRange2099 i (by omega) h889260
  by_cases h889760 : i < 889760
  · exact icsRange2100 i (by omega) h889760
  by_cases h890260 : i < 890260
  · exact icsRange2101 i (by omega) h890260
  exact icsRange2102 i (by omega) (by omega)

end Ant
