import LplCerts.ImpCases.Data

/-! Node checks 207419–208190 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange681 : ∀ i, 207419 ≤ i → i < 207541 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207419 122 = true)

theorem icsRange682 : ∀ i, 207541 ≤ i → i < 207655 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207541 114 = true)

theorem icsRange683 : ∀ i, 207655 ≤ i → i < 207667 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207655 12 = true)

theorem icsRange684 : ∀ i, 207667 ≤ i → i < 207691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207667 24 = true)

theorem icsRange685 : ∀ i, 207691 ≤ i → i < 208191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207691 500 = true)

theorem icsSpan114 : ∀ i, 207419 ≤ i → i < 208191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h207541 : i < 207541
  · exact icsRange681 i (by omega) h207541
  by_cases h207655 : i < 207655
  · exact icsRange682 i (by omega) h207655
  by_cases h207667 : i < 207667
  · exact icsRange683 i (by omega) h207667
  by_cases h207691 : i < 207691
  · exact icsRange684 i (by omega) h207691
  exact icsRange685 i (by omega) (by omega)

end Ant
