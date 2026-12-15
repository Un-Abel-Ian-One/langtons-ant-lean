import LplCerts.ImpCases.Data

/-! Node checks 495725–499724 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1300 : ∀ i, 495725 ≤ i → i < 496225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 495725 500 = true)

theorem icsRange1301 : ∀ i, 496225 ≤ i → i < 496725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 496225 500 = true)

theorem icsRange1302 : ∀ i, 496725 ≤ i → i < 497225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 496725 500 = true)

theorem icsRange1303 : ∀ i, 497225 ≤ i → i < 497725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 497225 500 = true)

theorem icsRange1304 : ∀ i, 497725 ≤ i → i < 498225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 497725 500 = true)

theorem icsRange1305 : ∀ i, 498225 ≤ i → i < 498725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 498225 500 = true)

theorem icsRange1306 : ∀ i, 498725 ≤ i → i < 499225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 498725 500 = true)

theorem icsRange1307 : ∀ i, 499225 ≤ i → i < 499725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 499225 500 = true)

theorem icsSpan190 : ∀ i, 495725 ≤ i → i < 499725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h496225 : i < 496225
  · exact icsRange1300 i (by omega) h496225
  by_cases h496725 : i < 496725
  · exact icsRange1301 i (by omega) h496725
  by_cases h497225 : i < 497225
  · exact icsRange1302 i (by omega) h497225
  by_cases h497725 : i < 497725
  · exact icsRange1303 i (by omega) h497725
  by_cases h498225 : i < 498225
  · exact icsRange1304 i (by omega) h498225
  by_cases h498725 : i < 498725
  · exact icsRange1305 i (by omega) h498725
  by_cases h499225 : i < 499225
  · exact icsRange1306 i (by omega) h499225
  exact icsRange1307 i (by omega) (by omega)

end Ant
