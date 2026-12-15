import LplCerts.ImpCases.Data

/-! Node checks 304003–308002 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange897 : ∀ i, 304003 ≤ i → i < 304503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 304003 500 = true)

theorem icsRange898 : ∀ i, 304503 ≤ i → i < 305003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 304503 500 = true)

theorem icsRange899 : ∀ i, 305003 ≤ i → i < 305503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 305003 500 = true)

theorem icsRange900 : ∀ i, 305503 ≤ i → i < 306003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 305503 500 = true)

theorem icsRange901 : ∀ i, 306003 ≤ i → i < 306503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 306003 500 = true)

theorem icsRange902 : ∀ i, 306503 ≤ i → i < 307003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 306503 500 = true)

theorem icsRange903 : ∀ i, 307003 ≤ i → i < 307503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 307003 500 = true)

theorem icsRange904 : ∀ i, 307503 ≤ i → i < 308003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 307503 500 = true)

theorem icsSpan142 : ∀ i, 304003 ≤ i → i < 308003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h304503 : i < 304503
  · exact icsRange897 i (by omega) h304503
  by_cases h305003 : i < 305003
  · exact icsRange898 i (by omega) h305003
  by_cases h305503 : i < 305503
  · exact icsRange899 i (by omega) h305503
  by_cases h306003 : i < 306003
  · exact icsRange900 i (by omega) h306003
  by_cases h306503 : i < 306503
  · exact icsRange901 i (by omega) h306503
  by_cases h307003 : i < 307003
  · exact icsRange902 i (by omega) h307003
  by_cases h307503 : i < 307503
  · exact icsRange903 i (by omega) h307503
  exact icsRange904 i (by omega) (by omega)

end Ant
