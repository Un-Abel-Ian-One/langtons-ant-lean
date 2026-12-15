import LplCerts.ImpCases.Data

/-! Node checks 418758–422757 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1144 : ∀ i, 418758 ≤ i → i < 419258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 418758 500 = true)

theorem icsRange1145 : ∀ i, 419258 ≤ i → i < 419758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 419258 500 = true)

theorem icsRange1146 : ∀ i, 419758 ≤ i → i < 420258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 419758 500 = true)

theorem icsRange1147 : ∀ i, 420258 ≤ i → i < 420758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 420258 500 = true)

theorem icsRange1148 : ∀ i, 420758 ≤ i → i < 421258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 420758 500 = true)

theorem icsRange1149 : ∀ i, 421258 ≤ i → i < 421758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 421258 500 = true)

theorem icsRange1150 : ∀ i, 421758 ≤ i → i < 422258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 421758 500 = true)

theorem icsRange1151 : ∀ i, 422258 ≤ i → i < 422758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 422258 500 = true)

theorem icsSpan172 : ∀ i, 418758 ≤ i → i < 422758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h419258 : i < 419258
  · exact icsRange1144 i (by omega) h419258
  by_cases h419758 : i < 419758
  · exact icsRange1145 i (by omega) h419758
  by_cases h420258 : i < 420258
  · exact icsRange1146 i (by omega) h420258
  by_cases h420758 : i < 420758
  · exact icsRange1147 i (by omega) h420758
  by_cases h421258 : i < 421258
  · exact icsRange1148 i (by omega) h421258
  by_cases h421758 : i < 421758
  · exact icsRange1149 i (by omega) h421758
  by_cases h422258 : i < 422258
  · exact icsRange1150 i (by omega) h422258
  exact icsRange1151 i (by omega) (by omega)

end Ant
