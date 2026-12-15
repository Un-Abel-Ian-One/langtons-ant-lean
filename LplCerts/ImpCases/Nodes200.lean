import LplCerts.ImpCases.Data

/-! Node checks 539946–544233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1389 : ∀ i, 539946 ≤ i → i < 540446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 539946 500 = true)

theorem icsRange1390 : ∀ i, 540446 ≤ i → i < 540734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 540446 288 = true)

theorem icsRange1391 : ∀ i, 540734 ≤ i → i < 541234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 540734 500 = true)

theorem icsRange1392 : ∀ i, 541234 ≤ i → i < 541734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 541234 500 = true)

theorem icsRange1393 : ∀ i, 541734 ≤ i → i < 542234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 541734 500 = true)

theorem icsRange1394 : ∀ i, 542234 ≤ i → i < 542734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 542234 500 = true)

theorem icsRange1395 : ∀ i, 542734 ≤ i → i < 543234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 542734 500 = true)

theorem icsRange1396 : ∀ i, 543234 ≤ i → i < 543734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 543234 500 = true)

theorem icsRange1397 : ∀ i, 543734 ≤ i → i < 544234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 543734 500 = true)

theorem icsSpan200 : ∀ i, 539946 ≤ i → i < 544234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h540446 : i < 540446
  · exact icsRange1389 i (by omega) h540446
  by_cases h540734 : i < 540734
  · exact icsRange1390 i (by omega) h540734
  by_cases h541234 : i < 541234
  · exact icsRange1391 i (by omega) h541234
  by_cases h541734 : i < 541734
  · exact icsRange1392 i (by omega) h541734
  by_cases h542234 : i < 542234
  · exact icsRange1393 i (by omega) h542234
  by_cases h542734 : i < 542734
  · exact icsRange1394 i (by omega) h542734
  by_cases h543234 : i < 543234
  · exact icsRange1395 i (by omega) h543234
  by_cases h543734 : i < 543734
  · exact icsRange1396 i (by omega) h543734
  exact icsRange1397 i (by omega) (by omega)

end Ant
