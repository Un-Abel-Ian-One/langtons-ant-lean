import LplCerts.ImpCases.Data

/-! Node checks 442543–447542 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1193 : ∀ i, 442543 ≤ i → i < 443043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 442543 500 = true)

theorem icsRange1194 : ∀ i, 443043 ≤ i → i < 443543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 443043 500 = true)

theorem icsRange1195 : ∀ i, 443543 ≤ i → i < 444043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 443543 500 = true)

theorem icsRange1196 : ∀ i, 444043 ≤ i → i < 444543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 444043 500 = true)

theorem icsRange1197 : ∀ i, 444543 ≤ i → i < 445043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 444543 500 = true)

theorem icsRange1198 : ∀ i, 445043 ≤ i → i < 445543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 445043 500 = true)

theorem icsRange1199 : ∀ i, 445543 ≤ i → i < 446043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 445543 500 = true)

theorem icsRange1200 : ∀ i, 446043 ≤ i → i < 446543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 446043 500 = true)

theorem icsRange1201 : ∀ i, 446543 ≤ i → i < 447043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 446543 500 = true)

theorem icsRange1202 : ∀ i, 447043 ≤ i → i < 447543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 447043 500 = true)

theorem icsSpan178 : ∀ i, 442543 ≤ i → i < 447543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h443043 : i < 443043
  · exact icsRange1193 i (by omega) h443043
  by_cases h443543 : i < 443543
  · exact icsRange1194 i (by omega) h443543
  by_cases h444043 : i < 444043
  · exact icsRange1195 i (by omega) h444043
  by_cases h444543 : i < 444543
  · exact icsRange1196 i (by omega) h444543
  by_cases h445043 : i < 445043
  · exact icsRange1197 i (by omega) h445043
  by_cases h445543 : i < 445543
  · exact icsRange1198 i (by omega) h445543
  by_cases h446043 : i < 446043
  · exact icsRange1199 i (by omega) h446043
  by_cases h446543 : i < 446543
  · exact icsRange1200 i (by omega) h446543
  by_cases h447043 : i < 447043
  · exact icsRange1201 i (by omega) h447043
  exact icsRange1202 i (by omega) (by omega)

end Ant
