import LplCerts.ImpCases.Data

/-! Node checks 487820–491319 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1284 : ∀ i, 487820 ≤ i → i < 488320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 487820 500 = true)

theorem icsRange1285 : ∀ i, 488320 ≤ i → i < 488820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 488320 500 = true)

theorem icsRange1286 : ∀ i, 488820 ≤ i → i < 489320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 488820 500 = true)

theorem icsRange1287 : ∀ i, 489320 ≤ i → i < 489820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 489320 500 = true)

theorem icsRange1288 : ∀ i, 489820 ≤ i → i < 490320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 489820 500 = true)

theorem icsRange1289 : ∀ i, 490320 ≤ i → i < 490820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 490320 500 = true)

theorem icsRange1290 : ∀ i, 490820 ≤ i → i < 491320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 490820 500 = true)

theorem icsSpan188 : ∀ i, 487820 ≤ i → i < 491320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h488320 : i < 488320
  · exact icsRange1284 i (by omega) h488320
  by_cases h488820 : i < 488820
  · exact icsRange1285 i (by omega) h488820
  by_cases h489320 : i < 489320
  · exact icsRange1286 i (by omega) h489320
  by_cases h489820 : i < 489820
  · exact icsRange1287 i (by omega) h489820
  by_cases h490320 : i < 490320
  · exact icsRange1288 i (by omega) h490320
  by_cases h490820 : i < 490820
  · exact icsRange1289 i (by omega) h490820
  exact icsRange1290 i (by omega) (by omega)

end Ant
