import LplCerts.ImpCases.Data

/-! Node checks 904760–908259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2131 : ∀ i, 904760 ≤ i → i < 905260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 904760 500 = true)

theorem icsRange2132 : ∀ i, 905260 ≤ i → i < 905760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 905260 500 = true)

theorem icsRange2133 : ∀ i, 905760 ≤ i → i < 906260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 905760 500 = true)

theorem icsRange2134 : ∀ i, 906260 ≤ i → i < 906760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 906260 500 = true)

theorem icsRange2135 : ∀ i, 906760 ≤ i → i < 907260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 906760 500 = true)

theorem icsRange2136 : ∀ i, 907260 ≤ i → i < 907760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 907260 500 = true)

theorem icsRange2137 : ∀ i, 907760 ≤ i → i < 908260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 907760 500 = true)

theorem icsSpan290 : ∀ i, 904760 ≤ i → i < 908260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h905260 : i < 905260
  · exact icsRange2131 i (by omega) h905260
  by_cases h905760 : i < 905760
  · exact icsRange2132 i (by omega) h905760
  by_cases h906260 : i < 906260
  · exact icsRange2133 i (by omega) h906260
  by_cases h906760 : i < 906760
  · exact icsRange2134 i (by omega) h906760
  by_cases h907260 : i < 907260
  · exact icsRange2135 i (by omega) h907260
  by_cases h907760 : i < 907760
  · exact icsRange2136 i (by omega) h907760
  exact icsRange2137 i (by omega) (by omega)

end Ant
