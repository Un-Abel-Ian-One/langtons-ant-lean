import LplCerts.ImpCases.Data

/-! Node checks 13725–14670 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange140 : ∀ i, 13725 ≤ i → i < 13740 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13725 15 = true)

theorem icsRange141 : ∀ i, 13740 ≤ i → i < 13765 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13740 25 = true)

theorem icsRange142 : ∀ i, 13765 ≤ i → i < 13785 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13765 20 = true)

theorem icsRange143 : ∀ i, 13785 ≤ i → i < 14285 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 13785 500 = true)

theorem icsRange144 : ∀ i, 14285 ≤ i → i < 14671 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 14285 386 = true)

theorem icsSpan28 : ∀ i, 13725 ≤ i → i < 14671 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h13740 : i < 13740
  · exact icsRange140 i (by omega) h13740
  by_cases h13765 : i < 13765
  · exact icsRange141 i (by omega) h13765
  by_cases h13785 : i < 13785
  · exact icsRange142 i (by omega) h13785
  by_cases h14285 : i < 14285
  · exact icsRange143 i (by omega) h14285
  exact icsRange144 i (by omega) (by omega)

end Ant
