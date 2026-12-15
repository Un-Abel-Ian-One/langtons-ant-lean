import LplCerts.ImpCases.Data

/-! Node checks 152446–152814 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange552 : ∀ i, 152446 ≤ i → i < 152519 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152446 73 = true)

theorem icsRange553 : ∀ i, 152519 ≤ i → i < 152579 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152519 60 = true)

theorem icsRange554 : ∀ i, 152579 ≤ i → i < 152729 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152579 150 = true)

theorem icsRange555 : ∀ i, 152729 ≤ i → i < 152803 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152729 74 = true)

theorem icsRange556 : ∀ i, 152803 ≤ i → i < 152815 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152803 12 = true)

theorem icsSpan97 : ∀ i, 152446 ≤ i → i < 152815 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h152519 : i < 152519
  · exact icsRange552 i (by omega) h152519
  by_cases h152579 : i < 152579
  · exact icsRange553 i (by omega) h152579
  by_cases h152729 : i < 152729
  · exact icsRange554 i (by omega) h152729
  by_cases h152803 : i < 152803
  · exact icsRange555 i (by omega) h152803
  exact icsRange556 i (by omega) (by omega)

end Ant
