import LplCerts.ImpCases.Data

/-! Node checks 237496–242995 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange753 : ∀ i, 237496 ≤ i → i < 237996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 237496 500 = true)

theorem icsRange754 : ∀ i, 237996 ≤ i → i < 238496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 237996 500 = true)

theorem icsRange755 : ∀ i, 238496 ≤ i → i < 238996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 238496 500 = true)

theorem icsRange756 : ∀ i, 238996 ≤ i → i < 239496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 238996 500 = true)

theorem icsRange757 : ∀ i, 239496 ≤ i → i < 239996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 239496 500 = true)

theorem icsRange758 : ∀ i, 239996 ≤ i → i < 240496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 239996 500 = true)

theorem icsRange759 : ∀ i, 240496 ≤ i → i < 240996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 240496 500 = true)

theorem icsRange760 : ∀ i, 240996 ≤ i → i < 241496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 240996 500 = true)

theorem icsRange761 : ∀ i, 241496 ≤ i → i < 241996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 241496 500 = true)

theorem icsRange762 : ∀ i, 241996 ≤ i → i < 242496 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 241996 500 = true)

theorem icsRange763 : ∀ i, 242496 ≤ i → i < 242996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 242496 500 = true)

theorem icsSpan124 : ∀ i, 237496 ≤ i → i < 242996 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h237996 : i < 237996
  · exact icsRange753 i (by omega) h237996
  by_cases h238496 : i < 238496
  · exact icsRange754 i (by omega) h238496
  by_cases h238996 : i < 238996
  · exact icsRange755 i (by omega) h238996
  by_cases h239496 : i < 239496
  · exact icsRange756 i (by omega) h239496
  by_cases h239996 : i < 239996
  · exact icsRange757 i (by omega) h239996
  by_cases h240496 : i < 240496
  · exact icsRange758 i (by omega) h240496
  by_cases h240996 : i < 240996
  · exact icsRange759 i (by omega) h240996
  by_cases h241496 : i < 241496
  · exact icsRange760 i (by omega) h241496
  by_cases h241996 : i < 241996
  · exact icsRange761 i (by omega) h241996
  by_cases h242496 : i < 242496
  · exact icsRange762 i (by omega) h242496
  exact icsRange763 i (by omega) (by omega)

end Ant
