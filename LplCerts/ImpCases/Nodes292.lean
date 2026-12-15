import LplCerts.ImpCases.Data

/-! Node checks 911760–915259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2145 : ∀ i, 911760 ≤ i → i < 912260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 911760 500 = true)

theorem icsRange2146 : ∀ i, 912260 ≤ i → i < 912760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 912260 500 = true)

theorem icsRange2147 : ∀ i, 912760 ≤ i → i < 913260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 912760 500 = true)

theorem icsRange2148 : ∀ i, 913260 ≤ i → i < 913760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 913260 500 = true)

theorem icsRange2149 : ∀ i, 913760 ≤ i → i < 914260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 913760 500 = true)

theorem icsRange2150 : ∀ i, 914260 ≤ i → i < 914760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 914260 500 = true)

theorem icsRange2151 : ∀ i, 914760 ≤ i → i < 915260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 914760 500 = true)

theorem icsSpan292 : ∀ i, 911760 ≤ i → i < 915260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h912260 : i < 912260
  · exact icsRange2145 i (by omega) h912260
  by_cases h912760 : i < 912760
  · exact icsRange2146 i (by omega) h912760
  by_cases h913260 : i < 913260
  · exact icsRange2147 i (by omega) h913260
  by_cases h913760 : i < 913760
  · exact icsRange2148 i (by omega) h913760
  by_cases h914260 : i < 914260
  · exact icsRange2149 i (by omega) h914260
  by_cases h914760 : i < 914760
  · exact icsRange2150 i (by omega) h914760
  exact icsRange2151 i (by omega) (by omega)

end Ant
