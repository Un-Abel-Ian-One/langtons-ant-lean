import LplCerts.ImpCases.Data

/-! Node checks 669310–672116 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1658 : ∀ i, 669310 ≤ i → i < 669810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 669310 500 = true)

theorem icsRange1659 : ∀ i, 669810 ≤ i → i < 670310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 669810 500 = true)

theorem icsRange1660 : ∀ i, 670310 ≤ i → i < 670810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 670310 500 = true)

theorem icsRange1661 : ∀ i, 670810 ≤ i → i < 671310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 670810 500 = true)

theorem icsRange1662 : ∀ i, 671310 ≤ i → i < 671810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 671310 500 = true)

theorem icsRange1663 : ∀ i, 671810 ≤ i → i < 672117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 671810 307 = true)

theorem icsSpan232 : ∀ i, 669310 ≤ i → i < 672117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h669810 : i < 669810
  · exact icsRange1658 i (by omega) h669810
  by_cases h670310 : i < 670310
  · exact icsRange1659 i (by omega) h670310
  by_cases h670810 : i < 670810
  · exact icsRange1660 i (by omega) h670810
  by_cases h671310 : i < 671310
  · exact icsRange1661 i (by omega) h671310
  by_cases h671810 : i < 671810
  · exact icsRange1662 i (by omega) h671810
  exact icsRange1663 i (by omega) (by omega)

end Ant
