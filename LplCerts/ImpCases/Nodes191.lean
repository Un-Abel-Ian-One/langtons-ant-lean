import LplCerts.ImpCases.Data

/-! Node checks 499725–503724 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1308 : ∀ i, 499725 ≤ i → i < 500225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 499725 500 = true)

theorem icsRange1309 : ∀ i, 500225 ≤ i → i < 500725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 500225 500 = true)

theorem icsRange1310 : ∀ i, 500725 ≤ i → i < 501225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 500725 500 = true)

theorem icsRange1311 : ∀ i, 501225 ≤ i → i < 501725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 501225 500 = true)

theorem icsRange1312 : ∀ i, 501725 ≤ i → i < 502225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 501725 500 = true)

theorem icsRange1313 : ∀ i, 502225 ≤ i → i < 502725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 502225 500 = true)

theorem icsRange1314 : ∀ i, 502725 ≤ i → i < 503225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 502725 500 = true)

theorem icsRange1315 : ∀ i, 503225 ≤ i → i < 503725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 503225 500 = true)

theorem icsSpan191 : ∀ i, 499725 ≤ i → i < 503725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h500225 : i < 500225
  · exact icsRange1308 i (by omega) h500225
  by_cases h500725 : i < 500725
  · exact icsRange1309 i (by omega) h500725
  by_cases h501225 : i < 501225
  · exact icsRange1310 i (by omega) h501225
  by_cases h501725 : i < 501725
  · exact icsRange1311 i (by omega) h501725
  by_cases h502225 : i < 502225
  · exact icsRange1312 i (by omega) h502225
  by_cases h502725 : i < 502725
  · exact icsRange1313 i (by omega) h502725
  by_cases h503225 : i < 503225
  · exact icsRange1314 i (by omega) h503225
  exact icsRange1315 i (by omega) (by omega)

end Ant
