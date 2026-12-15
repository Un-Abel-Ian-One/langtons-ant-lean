import LplCerts.ImpCases.Data

/-! Node checks 465001–469407 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1238 : ∀ i, 465001 ≤ i → i < 465501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 465001 500 = true)

theorem icsRange1239 : ∀ i, 465501 ≤ i → i < 465997 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 465501 496 = true)

theorem icsRange1240 : ∀ i, 465997 ≤ i → i < 466408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 465997 411 = true)

theorem icsRange1241 : ∀ i, 466408 ≤ i → i < 466908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 466408 500 = true)

theorem icsRange1242 : ∀ i, 466908 ≤ i → i < 467408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 466908 500 = true)

theorem icsRange1243 : ∀ i, 467408 ≤ i → i < 467908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 467408 500 = true)

theorem icsRange1244 : ∀ i, 467908 ≤ i → i < 468408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 467908 500 = true)

theorem icsRange1245 : ∀ i, 468408 ≤ i → i < 468908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 468408 500 = true)

theorem icsRange1246 : ∀ i, 468908 ≤ i → i < 469408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 468908 500 = true)

theorem icsSpan183 : ∀ i, 465001 ≤ i → i < 469408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h465501 : i < 465501
  · exact icsRange1238 i (by omega) h465501
  by_cases h465997 : i < 465997
  · exact icsRange1239 i (by omega) h465997
  by_cases h466408 : i < 466408
  · exact icsRange1240 i (by omega) h466408
  by_cases h466908 : i < 466908
  · exact icsRange1241 i (by omega) h466908
  by_cases h467408 : i < 467408
  · exact icsRange1242 i (by omega) h467408
  by_cases h467908 : i < 467908
  · exact icsRange1243 i (by omega) h467908
  by_cases h468408 : i < 468408
  · exact icsRange1244 i (by omega) h468408
  by_cases h468908 : i < 468908
  · exact icsRange1245 i (by omega) h468908
  exact icsRange1246 i (by omega) (by omega)

end Ant
