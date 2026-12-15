import LplCerts.ImpCases.Data

/-! Node checks 322959–324358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange937 : ∀ i, 322959 ≤ i → i < 323459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 322959 500 = true)

theorem icsRange938 : ∀ i, 323459 ≤ i → i < 323886 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 323459 427 = true)

theorem icsRange939 : ∀ i, 323886 ≤ i → i < 324279 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 323886 393 = true)

theorem icsRange940 : ∀ i, 324279 ≤ i → i < 324332 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 324279 53 = true)

theorem icsRange941 : ∀ i, 324332 ≤ i → i < 324359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 324332 27 = true)

theorem icsSpan147 : ∀ i, 322959 ≤ i → i < 324359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h323459 : i < 323459
  · exact icsRange937 i (by omega) h323459
  by_cases h323886 : i < 323886
  · exact icsRange938 i (by omega) h323886
  by_cases h324279 : i < 324279
  · exact icsRange939 i (by omega) h324279
  by_cases h324332 : i < 324332
  · exact icsRange940 i (by omega) h324332
  exact icsRange941 i (by omega) (by omega)

end Ant
