import LplCerts.ImpCases.Data

/-! Node checks 410056–412757 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1125 : ∀ i, 410056 ≤ i → i < 410556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 410056 500 = true)

theorem icsRange1126 : ∀ i, 410556 ≤ i → i < 411033 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 410556 477 = true)

theorem icsRange1127 : ∀ i, 411033 ≤ i → i < 411169 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 411033 136 = true)

theorem icsRange1128 : ∀ i, 411169 ≤ i → i < 411258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 411169 89 = true)

theorem icsRange1129 : ∀ i, 411258 ≤ i → i < 411758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 411258 500 = true)

theorem icsRange1130 : ∀ i, 411758 ≤ i → i < 412258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 411758 500 = true)

theorem icsRange1131 : ∀ i, 412258 ≤ i → i < 412758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 412258 500 = true)

theorem icsSpan170 : ∀ i, 410056 ≤ i → i < 412758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h410556 : i < 410556
  · exact icsRange1125 i (by omega) h410556
  by_cases h411033 : i < 411033
  · exact icsRange1126 i (by omega) h411033
  by_cases h411169 : i < 411169
  · exact icsRange1127 i (by omega) h411169
  by_cases h411258 : i < 411258
  · exact icsRange1128 i (by omega) h411258
  by_cases h411758 : i < 411758
  · exact icsRange1129 i (by omega) h411758
  by_cases h412258 : i < 412258
  · exact icsRange1130 i (by omega) h412258
  exact icsRange1131 i (by omega) (by omega)

end Ant
