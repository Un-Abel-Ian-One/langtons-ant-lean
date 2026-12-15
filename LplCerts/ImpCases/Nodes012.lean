import LplCerts.ImpCases.Data

/-! Node checks 2998–3768 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange60 : ∀ i, 2998 ≤ i → i < 3050 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2998 52 = true)

theorem icsRange61 : ∀ i, 3050 ≤ i → i < 3311 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3050 261 = true)

theorem icsRange62 : ∀ i, 3311 ≤ i → i < 3463 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3311 152 = true)

theorem icsRange63 : ∀ i, 3463 ≤ i → i < 3646 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3463 183 = true)

theorem icsRange64 : ∀ i, 3646 ≤ i → i < 3769 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 3646 123 = true)

theorem icsSpan12 : ∀ i, 2998 ≤ i → i < 3769 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h3050 : i < 3050
  · exact icsRange60 i (by omega) h3050
  by_cases h3311 : i < 3311
  · exact icsRange61 i (by omega) h3311
  by_cases h3463 : i < 3463
  · exact icsRange62 i (by omega) h3463
  by_cases h3646 : i < 3646
  · exact icsRange63 i (by omega) h3646
  exact icsRange64 i (by omega) (by omega)

end Ant
