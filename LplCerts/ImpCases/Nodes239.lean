import LplCerts.ImpCases.Data

/-! Node checks 696381–700380 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1713 : ∀ i, 696381 ≤ i → i < 696881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 696381 500 = true)

theorem icsRange1714 : ∀ i, 696881 ≤ i → i < 697381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 696881 500 = true)

theorem icsRange1715 : ∀ i, 697381 ≤ i → i < 697881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 697381 500 = true)

theorem icsRange1716 : ∀ i, 697881 ≤ i → i < 698381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 697881 500 = true)

theorem icsRange1717 : ∀ i, 698381 ≤ i → i < 698881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 698381 500 = true)

theorem icsRange1718 : ∀ i, 698881 ≤ i → i < 699381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 698881 500 = true)

theorem icsRange1719 : ∀ i, 699381 ≤ i → i < 699881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 699381 500 = true)

theorem icsRange1720 : ∀ i, 699881 ≤ i → i < 700381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 699881 500 = true)

theorem icsSpan239 : ∀ i, 696381 ≤ i → i < 700381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h696881 : i < 696881
  · exact icsRange1713 i (by omega) h696881
  by_cases h697381 : i < 697381
  · exact icsRange1714 i (by omega) h697381
  by_cases h697881 : i < 697881
  · exact icsRange1715 i (by omega) h697881
  by_cases h698381 : i < 698381
  · exact icsRange1716 i (by omega) h698381
  by_cases h698881 : i < 698881
  · exact icsRange1717 i (by omega) h698881
  by_cases h699381 : i < 699381
  · exact icsRange1718 i (by omega) h699381
  by_cases h699881 : i < 699881
  · exact icsRange1719 i (by omega) h699881
  exact icsRange1720 i (by omega) (by omega)

end Ant
