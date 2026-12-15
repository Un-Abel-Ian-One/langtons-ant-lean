import LplCerts.ImpCases.Data

/-! Node checks 9061–10150 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange110 : ∀ i, 9061 ≤ i → i < 9320 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 9061 259 = true)

theorem icsRange111 : ∀ i, 9320 ≤ i → i < 9598 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 9320 278 = true)

theorem icsRange112 : ∀ i, 9598 ≤ i → i < 9822 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 9598 224 = true)

theorem icsRange113 : ∀ i, 9822 ≤ i → i < 9947 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 9822 125 = true)

theorem icsRange114 : ∀ i, 9947 ≤ i → i < 10151 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 9947 204 = true)

theorem icsSpan22 : ∀ i, 9061 ≤ i → i < 10151 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h9320 : i < 9320
  · exact icsRange110 i (by omega) h9320
  by_cases h9598 : i < 9598
  · exact icsRange111 i (by omega) h9598
  by_cases h9822 : i < 9822
  · exact icsRange112 i (by omega) h9822
  by_cases h9947 : i < 9947
  · exact icsRange113 i (by omega) h9947
  exact icsRange114 i (by omega) (by omega)

end Ant
