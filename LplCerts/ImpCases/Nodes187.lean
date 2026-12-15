import LplCerts.ImpCases.Data

/-! Node checks 482820–487819 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1274 : ∀ i, 482820 ≤ i → i < 483320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 482820 500 = true)

theorem icsRange1275 : ∀ i, 483320 ≤ i → i < 483820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 483320 500 = true)

theorem icsRange1276 : ∀ i, 483820 ≤ i → i < 484320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 483820 500 = true)

theorem icsRange1277 : ∀ i, 484320 ≤ i → i < 484820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 484320 500 = true)

theorem icsRange1278 : ∀ i, 484820 ≤ i → i < 485320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 484820 500 = true)

theorem icsRange1279 : ∀ i, 485320 ≤ i → i < 485820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 485320 500 = true)

theorem icsRange1280 : ∀ i, 485820 ≤ i → i < 486320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 485820 500 = true)

theorem icsRange1281 : ∀ i, 486320 ≤ i → i < 486820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 486320 500 = true)

theorem icsRange1282 : ∀ i, 486820 ≤ i → i < 487320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 486820 500 = true)

theorem icsRange1283 : ∀ i, 487320 ≤ i → i < 487820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 487320 500 = true)

theorem icsSpan187 : ∀ i, 482820 ≤ i → i < 487820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h483320 : i < 483320
  · exact icsRange1274 i (by omega) h483320
  by_cases h483820 : i < 483820
  · exact icsRange1275 i (by omega) h483820
  by_cases h484320 : i < 484320
  · exact icsRange1276 i (by omega) h484320
  by_cases h484820 : i < 484820
  · exact icsRange1277 i (by omega) h484820
  by_cases h485320 : i < 485320
  · exact icsRange1278 i (by omega) h485320
  by_cases h485820 : i < 485820
  · exact icsRange1279 i (by omega) h485820
  by_cases h486320 : i < 486320
  · exact icsRange1280 i (by omega) h486320
  by_cases h486820 : i < 486820
  · exact icsRange1281 i (by omega) h486820
  by_cases h487320 : i < 487320
  · exact icsRange1282 i (by omega) h487320
  exact icsRange1283 i (by omega) (by omega)

end Ant
