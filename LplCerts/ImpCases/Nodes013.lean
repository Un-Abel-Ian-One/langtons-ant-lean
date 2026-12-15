import LplCerts.ImpCases.Data

/-! Node checks 3769–4109 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange65 : ∀ i, 3769 ≤ i → i < 3828 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3769 59 = true)

theorem icsRange66 : ∀ i, 3828 ≤ i → i < 3975 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3828 147 = true)

theorem icsRange67 : ∀ i, 3975 ≤ i → i < 4008 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3975 33 = true)

theorem icsRange68 : ∀ i, 4008 ≤ i → i < 4044 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4008 36 = true)

theorem icsRange69 : ∀ i, 4044 ≤ i → i < 4110 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4044 66 = true)

theorem icsSpan13 : ∀ i, 3769 ≤ i → i < 4110 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h3828 : i < 3828
  · exact icsRange65 i (by omega) h3828
  by_cases h3975 : i < 3975
  · exact icsRange66 i (by omega) h3975
  by_cases h4008 : i < 4008
  · exact icsRange67 i (by omega) h4008
  by_cases h4044 : i < 4044
  · exact icsRange68 i (by omega) h4044
  exact icsRange69 i (by omega) (by omega)

end Ant
