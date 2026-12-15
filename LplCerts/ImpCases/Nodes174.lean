import LplCerts.ImpCases.Data

/-! Node checks 425092–430453 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1157 : ∀ i, 425092 ≤ i → i < 425454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 425092 362 = true)

theorem icsRange1158 : ∀ i, 425454 ≤ i → i < 425954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 425454 500 = true)

theorem icsRange1159 : ∀ i, 425954 ≤ i → i < 426454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 425954 500 = true)

theorem icsRange1160 : ∀ i, 426454 ≤ i → i < 426954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 426454 500 = true)

theorem icsRange1161 : ∀ i, 426954 ≤ i → i < 427454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 426954 500 = true)

theorem icsRange1162 : ∀ i, 427454 ≤ i → i < 427954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 427454 500 = true)

theorem icsRange1163 : ∀ i, 427954 ≤ i → i < 428454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 427954 500 = true)

theorem icsRange1164 : ∀ i, 428454 ≤ i → i < 428954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 428454 500 = true)

theorem icsRange1165 : ∀ i, 428954 ≤ i → i < 429454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 428954 500 = true)

theorem icsRange1166 : ∀ i, 429454 ≤ i → i < 429954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 429454 500 = true)

theorem icsRange1167 : ∀ i, 429954 ≤ i → i < 430454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 429954 500 = true)

theorem icsSpan174 : ∀ i, 425092 ≤ i → i < 430454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h425454 : i < 425454
  · exact icsRange1157 i (by omega) h425454
  by_cases h425954 : i < 425954
  · exact icsRange1158 i (by omega) h425954
  by_cases h426454 : i < 426454
  · exact icsRange1159 i (by omega) h426454
  by_cases h426954 : i < 426954
  · exact icsRange1160 i (by omega) h426954
  by_cases h427454 : i < 427454
  · exact icsRange1161 i (by omega) h427454
  by_cases h427954 : i < 427954
  · exact icsRange1162 i (by omega) h427954
  by_cases h428454 : i < 428454
  · exact icsRange1163 i (by omega) h428454
  by_cases h428954 : i < 428954
  · exact icsRange1164 i (by omega) h428954
  by_cases h429454 : i < 429454
  · exact icsRange1165 i (by omega) h429454
  by_cases h429954 : i < 429954
  · exact icsRange1166 i (by omega) h429954
  exact icsRange1167 i (by omega) (by omega)

end Ant
