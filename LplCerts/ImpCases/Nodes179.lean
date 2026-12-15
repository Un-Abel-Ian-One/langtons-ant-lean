import LplCerts.ImpCases.Data

/-! Node checks 447543–451542 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1203 : ∀ i, 447543 ≤ i → i < 448043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 447543 500 = true)

theorem icsRange1204 : ∀ i, 448043 ≤ i → i < 448543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 448043 500 = true)

theorem icsRange1205 : ∀ i, 448543 ≤ i → i < 449043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 448543 500 = true)

theorem icsRange1206 : ∀ i, 449043 ≤ i → i < 449543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 449043 500 = true)

theorem icsRange1207 : ∀ i, 449543 ≤ i → i < 450043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 449543 500 = true)

theorem icsRange1208 : ∀ i, 450043 ≤ i → i < 450543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 450043 500 = true)

theorem icsRange1209 : ∀ i, 450543 ≤ i → i < 451043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 450543 500 = true)

theorem icsRange1210 : ∀ i, 451043 ≤ i → i < 451543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 451043 500 = true)

theorem icsSpan179 : ∀ i, 447543 ≤ i → i < 451543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h448043 : i < 448043
  · exact icsRange1203 i (by omega) h448043
  by_cases h448543 : i < 448543
  · exact icsRange1204 i (by omega) h448543
  by_cases h449043 : i < 449043
  · exact icsRange1205 i (by omega) h449043
  by_cases h449543 : i < 449543
  · exact icsRange1206 i (by omega) h449543
  by_cases h450043 : i < 450043
  · exact icsRange1207 i (by omega) h450043
  by_cases h450543 : i < 450543
  · exact icsRange1208 i (by omega) h450543
  by_cases h451043 : i < 451043
  · exact icsRange1209 i (by omega) h451043
  exact icsRange1210 i (by omega) (by omega)

end Ant
