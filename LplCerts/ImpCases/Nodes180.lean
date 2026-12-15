import LplCerts.ImpCases.Data

/-! Node checks 451543–456500 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1211 : ∀ i, 451543 ≤ i → i < 452043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 451543 500 = true)

theorem icsRange1212 : ∀ i, 452043 ≤ i → i < 452501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 452043 458 = true)

theorem icsRange1213 : ∀ i, 452501 ≤ i → i < 453001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 452501 500 = true)

theorem icsRange1214 : ∀ i, 453001 ≤ i → i < 453501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 453001 500 = true)

theorem icsRange1215 : ∀ i, 453501 ≤ i → i < 454001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 453501 500 = true)

theorem icsRange1216 : ∀ i, 454001 ≤ i → i < 454501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 454001 500 = true)

theorem icsRange1217 : ∀ i, 454501 ≤ i → i < 455001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 454501 500 = true)

theorem icsRange1218 : ∀ i, 455001 ≤ i → i < 455501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 455001 500 = true)

theorem icsRange1219 : ∀ i, 455501 ≤ i → i < 456001 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 455501 500 = true)

theorem icsRange1220 : ∀ i, 456001 ≤ i → i < 456501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 456001 500 = true)

theorem icsSpan180 : ∀ i, 451543 ≤ i → i < 456501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h452043 : i < 452043
  · exact icsRange1211 i (by omega) h452043
  by_cases h452501 : i < 452501
  · exact icsRange1212 i (by omega) h452501
  by_cases h453001 : i < 453001
  · exact icsRange1213 i (by omega) h453001
  by_cases h453501 : i < 453501
  · exact icsRange1214 i (by omega) h453501
  by_cases h454001 : i < 454001
  · exact icsRange1215 i (by omega) h454001
  by_cases h454501 : i < 454501
  · exact icsRange1216 i (by omega) h454501
  by_cases h455001 : i < 455001
  · exact icsRange1217 i (by omega) h455001
  by_cases h455501 : i < 455501
  · exact icsRange1218 i (by omega) h455501
  by_cases h456001 : i < 456001
  · exact icsRange1219 i (by omega) h456001
  exact icsRange1220 i (by omega) (by omega)

end Ant
