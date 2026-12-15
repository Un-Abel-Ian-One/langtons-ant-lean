import LplCerts.ImpCases.Data

/-! Node checks 21867–22199 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange180 : ∀ i, 21867 ≤ i → i < 21890 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21867 23 = true)

theorem icsRange181 : ∀ i, 21890 ≤ i → i < 21930 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21890 40 = true)

theorem icsRange182 : ∀ i, 21930 ≤ i → i < 21959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21930 29 = true)

theorem icsRange183 : ∀ i, 21959 ≤ i → i < 21972 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21959 13 = true)

theorem icsRange184 : ∀ i, 21972 ≤ i → i < 22200 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21972 228 = true)

theorem icsSpan36 : ∀ i, 21867 ≤ i → i < 22200 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h21890 : i < 21890
  · exact icsRange180 i (by omega) h21890
  by_cases h21930 : i < 21930
  · exact icsRange181 i (by omega) h21930
  by_cases h21959 : i < 21959
  · exact icsRange182 i (by omega) h21959
  by_cases h21972 : i < 21972
  · exact icsRange183 i (by omega) h21972
  exact icsRange184 i (by omega) (by omega)

end Ant
