import LplCerts.ImpCases.Data

/-! Node checks 473908–477907 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1256 : ∀ i, 473908 ≤ i → i < 474408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 473908 500 = true)

theorem icsRange1257 : ∀ i, 474408 ≤ i → i < 474908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 474408 500 = true)

theorem icsRange1258 : ∀ i, 474908 ≤ i → i < 475408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 474908 500 = true)

theorem icsRange1259 : ∀ i, 475408 ≤ i → i < 475908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 475408 500 = true)

theorem icsRange1260 : ∀ i, 475908 ≤ i → i < 476408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 475908 500 = true)

theorem icsRange1261 : ∀ i, 476408 ≤ i → i < 476908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 476408 500 = true)

theorem icsRange1262 : ∀ i, 476908 ≤ i → i < 477408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 476908 500 = true)

theorem icsRange1263 : ∀ i, 477408 ≤ i → i < 477908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 477408 500 = true)

theorem icsSpan185 : ∀ i, 473908 ≤ i → i < 477908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h474408 : i < 474408
  · exact icsRange1256 i (by omega) h474408
  by_cases h474908 : i < 474908
  · exact icsRange1257 i (by omega) h474908
  by_cases h475408 : i < 475408
  · exact icsRange1258 i (by omega) h475408
  by_cases h475908 : i < 475908
  · exact icsRange1259 i (by omega) h475908
  by_cases h476408 : i < 476408
  · exact icsRange1260 i (by omega) h476408
  by_cases h476908 : i < 476908
  · exact icsRange1261 i (by omega) h476908
  by_cases h477408 : i < 477408
  · exact icsRange1262 i (by omega) h477408
  exact icsRange1263 i (by omega) (by omega)

end Ant
