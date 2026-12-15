import LplCerts.ImpCases.Data

/-! Node checks 890760–894259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2103 : ∀ i, 890760 ≤ i → i < 891260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 890760 500 = true)

theorem icsRange2104 : ∀ i, 891260 ≤ i → i < 891760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 891260 500 = true)

theorem icsRange2105 : ∀ i, 891760 ≤ i → i < 892260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 891760 500 = true)

theorem icsRange2106 : ∀ i, 892260 ≤ i → i < 892760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 892260 500 = true)

theorem icsRange2107 : ∀ i, 892760 ≤ i → i < 893260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 892760 500 = true)

theorem icsRange2108 : ∀ i, 893260 ≤ i → i < 893760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 893260 500 = true)

theorem icsRange2109 : ∀ i, 893760 ≤ i → i < 894260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 893760 500 = true)

theorem icsSpan286 : ∀ i, 890760 ≤ i → i < 894260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h891260 : i < 891260
  · exact icsRange2103 i (by omega) h891260
  by_cases h891760 : i < 891760
  · exact icsRange2104 i (by omega) h891760
  by_cases h892260 : i < 892260
  · exact icsRange2105 i (by omega) h892260
  by_cases h892760 : i < 892760
  · exact icsRange2106 i (by omega) h892760
  by_cases h893260 : i < 893260
  · exact icsRange2107 i (by omega) h893260
  by_cases h893760 : i < 893760
  · exact icsRange2108 i (by omega) h893760
  exact icsRange2109 i (by omega) (by omega)

end Ant
