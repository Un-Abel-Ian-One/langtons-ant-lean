import LplCerts.ImpCases.Data

/-! Node checks 622387–625957 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1558 : ∀ i, 622387 ≤ i → i < 622447 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 622387 60 = true)

theorem icsRange1559 : ∀ i, 622447 ≤ i → i < 622458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 622447 11 = true)

theorem icsRange1560 : ∀ i, 622458 ≤ i → i < 622958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 622458 500 = true)

theorem icsRange1561 : ∀ i, 622958 ≤ i → i < 623458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 622958 500 = true)

theorem icsRange1562 : ∀ i, 623458 ≤ i → i < 623958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 623458 500 = true)

theorem icsRange1563 : ∀ i, 623958 ≤ i → i < 624458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 623958 500 = true)

theorem icsRange1564 : ∀ i, 624458 ≤ i → i < 624958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 624458 500 = true)

theorem icsRange1565 : ∀ i, 624958 ≤ i → i < 625458 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 624958 500 = true)

theorem icsRange1566 : ∀ i, 625458 ≤ i → i < 625958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 625458 500 = true)

theorem icsSpan220 : ∀ i, 622387 ≤ i → i < 625958 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h622447 : i < 622447
  · exact icsRange1558 i (by omega) h622447
  by_cases h622458 : i < 622458
  · exact icsRange1559 i (by omega) h622458
  by_cases h622958 : i < 622958
  · exact icsRange1560 i (by omega) h622958
  by_cases h623458 : i < 623458
  · exact icsRange1561 i (by omega) h623458
  by_cases h623958 : i < 623958
  · exact icsRange1562 i (by omega) h623958
  by_cases h624458 : i < 624458
  · exact icsRange1563 i (by omega) h624458
  by_cases h624958 : i < 624958
  · exact icsRange1564 i (by omega) h624958
  by_cases h625458 : i < 625458
  · exact icsRange1565 i (by omega) h625458
  exact icsRange1566 i (by omega) (by omega)

end Ant
