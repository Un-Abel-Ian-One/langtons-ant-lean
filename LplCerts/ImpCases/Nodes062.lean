import LplCerts.ImpCases.Data

/-! Node checks 62634–63300 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange324 : ∀ i, 62634 ≤ i → i < 62713 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62634 79 = true)

theorem icsRange325 : ∀ i, 62713 ≤ i → i < 62771 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62713 58 = true)

theorem icsRange326 : ∀ i, 62771 ≤ i → i < 62790 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62771 19 = true)

theorem icsRange327 : ∀ i, 62790 ≤ i → i < 62801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62790 11 = true)

theorem icsRange328 : ∀ i, 62801 ≤ i → i < 63301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 62801 500 = true)

theorem icsSpan62 : ∀ i, 62634 ≤ i → i < 63301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h62713 : i < 62713
  · exact icsRange324 i (by omega) h62713
  by_cases h62771 : i < 62771
  · exact icsRange325 i (by omega) h62771
  by_cases h62790 : i < 62790
  · exact icsRange326 i (by omega) h62790
  by_cases h62801 : i < 62801
  · exact icsRange327 i (by omega) h62801
  exact icsRange328 i (by omega) (by omega)

end Ant
