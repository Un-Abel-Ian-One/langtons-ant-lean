import LplCerts.ImpCases.Data

/-! Node checks 438454–442542 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1184 : ∀ i, 438454 ≤ i → i < 438849 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 438454 395 = true)

theorem icsRange1185 : ∀ i, 438849 ≤ i → i < 439043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 438849 194 = true)

theorem icsRange1186 : ∀ i, 439043 ≤ i → i < 439543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 439043 500 = true)

theorem icsRange1187 : ∀ i, 439543 ≤ i → i < 440043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 439543 500 = true)

theorem icsRange1188 : ∀ i, 440043 ≤ i → i < 440543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 440043 500 = true)

theorem icsRange1189 : ∀ i, 440543 ≤ i → i < 441043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 440543 500 = true)

theorem icsRange1190 : ∀ i, 441043 ≤ i → i < 441543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 441043 500 = true)

theorem icsRange1191 : ∀ i, 441543 ≤ i → i < 442043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 441543 500 = true)

theorem icsRange1192 : ∀ i, 442043 ≤ i → i < 442543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 442043 500 = true)

theorem icsSpan177 : ∀ i, 438454 ≤ i → i < 442543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h438849 : i < 438849
  · exact icsRange1184 i (by omega) h438849
  by_cases h439043 : i < 439043
  · exact icsRange1185 i (by omega) h439043
  by_cases h439543 : i < 439543
  · exact icsRange1186 i (by omega) h439543
  by_cases h440043 : i < 440043
  · exact icsRange1187 i (by omega) h440043
  by_cases h440543 : i < 440543
  · exact icsRange1188 i (by omega) h440543
  by_cases h441043 : i < 441043
  · exact icsRange1189 i (by omega) h441043
  by_cases h441543 : i < 441543
  · exact icsRange1190 i (by omega) h441543
  by_cases h442043 : i < 442043
  · exact icsRange1191 i (by omega) h442043
  exact icsRange1192 i (by omega) (by omega)

end Ant
