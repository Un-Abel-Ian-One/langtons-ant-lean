import LplCerts.ImpCases.Data

/-! Node checks 461001–465000 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1230 : ∀ i, 461001 ≤ i → i < 461501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 461001 500 = true)

theorem icsRange1231 : ∀ i, 461501 ≤ i → i < 462001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 461501 500 = true)

theorem icsRange1232 : ∀ i, 462001 ≤ i → i < 462501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 462001 500 = true)

theorem icsRange1233 : ∀ i, 462501 ≤ i → i < 463001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 462501 500 = true)

theorem icsRange1234 : ∀ i, 463001 ≤ i → i < 463501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 463001 500 = true)

theorem icsRange1235 : ∀ i, 463501 ≤ i → i < 464001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 463501 500 = true)

theorem icsRange1236 : ∀ i, 464001 ≤ i → i < 464501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 464001 500 = true)

theorem icsRange1237 : ∀ i, 464501 ≤ i → i < 465001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 464501 500 = true)

theorem icsSpan182 : ∀ i, 461001 ≤ i → i < 465001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h461501 : i < 461501
  · exact icsRange1230 i (by omega) h461501
  by_cases h462001 : i < 462001
  · exact icsRange1231 i (by omega) h462001
  by_cases h462501 : i < 462501
  · exact icsRange1232 i (by omega) h462501
  by_cases h463001 : i < 463001
  · exact icsRange1233 i (by omega) h463001
  by_cases h463501 : i < 463501
  · exact icsRange1234 i (by omega) h463501
  by_cases h464001 : i < 464001
  · exact icsRange1235 i (by omega) h464001
  by_cases h464501 : i < 464501
  · exact icsRange1236 i (by omega) h464501
  exact icsRange1237 i (by omega) (by omega)

end Ant
