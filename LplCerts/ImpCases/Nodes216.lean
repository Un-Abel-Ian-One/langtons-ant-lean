import LplCerts.ImpCases.Data

/-! Node checks 606323–610322 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1525 : ∀ i, 606323 ≤ i → i < 606823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 606323 500 = true)

theorem icsRange1526 : ∀ i, 606823 ≤ i → i < 607323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 606823 500 = true)

theorem icsRange1527 : ∀ i, 607323 ≤ i → i < 607823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 607323 500 = true)

theorem icsRange1528 : ∀ i, 607823 ≤ i → i < 608323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 607823 500 = true)

theorem icsRange1529 : ∀ i, 608323 ≤ i → i < 608823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 608323 500 = true)

theorem icsRange1530 : ∀ i, 608823 ≤ i → i < 609323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 608823 500 = true)

theorem icsRange1531 : ∀ i, 609323 ≤ i → i < 609823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 609323 500 = true)

theorem icsRange1532 : ∀ i, 609823 ≤ i → i < 610323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 609823 500 = true)

theorem icsSpan216 : ∀ i, 606323 ≤ i → i < 610323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h606823 : i < 606823
  · exact icsRange1525 i (by omega) h606823
  by_cases h607323 : i < 607323
  · exact icsRange1526 i (by omega) h607323
  by_cases h607823 : i < 607823
  · exact icsRange1527 i (by omega) h607823
  by_cases h608323 : i < 608323
  · exact icsRange1528 i (by omega) h608323
  by_cases h608823 : i < 608823
  · exact icsRange1529 i (by omega) h608823
  by_cases h609323 : i < 609323
  · exact icsRange1530 i (by omega) h609323
  by_cases h609823 : i < 609823
  · exact icsRange1531 i (by omega) h609823
  exact icsRange1532 i (by omega) (by omega)

end Ant
