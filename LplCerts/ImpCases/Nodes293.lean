import LplCerts.ImpCases.Data

/-! Node checks 915260–917825 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2152 : ∀ i, 915260 ≤ i → i < 915760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 915260 500 = true)

theorem icsRange2153 : ∀ i, 915760 ≤ i → i < 916260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 915760 500 = true)

theorem icsRange2154 : ∀ i, 916260 ≤ i → i < 916760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 916260 500 = true)

theorem icsRange2155 : ∀ i, 916760 ≤ i → i < 917260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 916760 500 = true)

theorem icsRange2156 : ∀ i, 917260 ≤ i → i < 917760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 917260 500 = true)

theorem icsRange2157 : ∀ i, 917760 ≤ i → i < 917826 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 917760 66 = true)

theorem icsSpan293 : ∀ i, 915260 ≤ i → i < 917826 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h915760 : i < 915760
  · exact icsRange2152 i (by omega) h915760
  by_cases h916260 : i < 916260
  · exact icsRange2153 i (by omega) h916260
  by_cases h916760 : i < 916760
  · exact icsRange2154 i (by omega) h916760
  by_cases h917260 : i < 917260
  · exact icsRange2155 i (by omega) h917260
  by_cases h917760 : i < 917760
  · exact icsRange2156 i (by omega) h917760
  exact icsRange2157 i (by omega) (by omega)

end Ant
