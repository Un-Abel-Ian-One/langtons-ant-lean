import LplCerts.ImpCases.Data

/-! Node checks 161839–165338 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange576 : ∀ i, 161839 ≤ i → i < 162339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 161839 500 = true)

theorem icsRange577 : ∀ i, 162339 ≤ i → i < 162839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 162339 500 = true)

theorem icsRange578 : ∀ i, 162839 ≤ i → i < 163339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 162839 500 = true)

theorem icsRange579 : ∀ i, 163339 ≤ i → i < 163839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 163339 500 = true)

theorem icsRange580 : ∀ i, 163839 ≤ i → i < 164339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 163839 500 = true)

theorem icsRange581 : ∀ i, 164339 ≤ i → i < 164839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 164339 500 = true)

theorem icsRange582 : ∀ i, 164839 ≤ i → i < 165339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 164839 500 = true)

theorem icsSpan100 : ∀ i, 161839 ≤ i → i < 165339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h162339 : i < 162339
  · exact icsRange576 i (by omega) h162339
  by_cases h162839 : i < 162839
  · exact icsRange577 i (by omega) h162839
  by_cases h163339 : i < 163339
  · exact icsRange578 i (by omega) h163339
  by_cases h163839 : i < 163839
  · exact icsRange579 i (by omega) h163839
  by_cases h164339 : i < 164339
  · exact icsRange580 i (by omega) h164339
  by_cases h164839 : i < 164839
  · exact icsRange581 i (by omega) h164839
  exact icsRange582 i (by omega) (by omega)

end Ant
