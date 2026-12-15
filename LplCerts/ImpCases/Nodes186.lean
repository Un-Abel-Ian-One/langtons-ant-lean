import LplCerts.ImpCases.Data

/-! Node checks 477908–482819 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1264 : ∀ i, 477908 ≤ i → i < 478408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 477908 500 = true)

theorem icsRange1265 : ∀ i, 478408 ≤ i → i < 478836 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 478408 428 = true)

theorem icsRange1266 : ∀ i, 478836 ≤ i → i < 479320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 478836 484 = true)

theorem icsRange1267 : ∀ i, 479320 ≤ i → i < 479820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 479320 500 = true)

theorem icsRange1268 : ∀ i, 479820 ≤ i → i < 480320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 479820 500 = true)

theorem icsRange1269 : ∀ i, 480320 ≤ i → i < 480820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 480320 500 = true)

theorem icsRange1270 : ∀ i, 480820 ≤ i → i < 481320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 480820 500 = true)

theorem icsRange1271 : ∀ i, 481320 ≤ i → i < 481820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 481320 500 = true)

theorem icsRange1272 : ∀ i, 481820 ≤ i → i < 482320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 481820 500 = true)

theorem icsRange1273 : ∀ i, 482320 ≤ i → i < 482820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 482320 500 = true)

theorem icsSpan186 : ∀ i, 477908 ≤ i → i < 482820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h478408 : i < 478408
  · exact icsRange1264 i (by omega) h478408
  by_cases h478836 : i < 478836
  · exact icsRange1265 i (by omega) h478836
  by_cases h479320 : i < 479320
  · exact icsRange1266 i (by omega) h479320
  by_cases h479820 : i < 479820
  · exact icsRange1267 i (by omega) h479820
  by_cases h480320 : i < 480320
  · exact icsRange1268 i (by omega) h480320
  by_cases h480820 : i < 480820
  · exact icsRange1269 i (by omega) h480820
  by_cases h481320 : i < 481320
  · exact icsRange1270 i (by omega) h481320
  by_cases h481820 : i < 481820
  · exact icsRange1271 i (by omega) h481820
  by_cases h482320 : i < 482320
  · exact icsRange1272 i (by omega) h482320
  exact icsRange1273 i (by omega) (by omega)

end Ant
