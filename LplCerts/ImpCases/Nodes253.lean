import LplCerts.ImpCases.Data

/-! Node checks 754260–758759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1830 : ∀ i, 754260 ≤ i → i < 754760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 754260 500 = true)

theorem icsRange1831 : ∀ i, 754760 ≤ i → i < 755260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 754760 500 = true)

theorem icsRange1832 : ∀ i, 755260 ≤ i → i < 755760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 755260 500 = true)

theorem icsRange1833 : ∀ i, 755760 ≤ i → i < 756260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 755760 500 = true)

theorem icsRange1834 : ∀ i, 756260 ≤ i → i < 756760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 756260 500 = true)

theorem icsRange1835 : ∀ i, 756760 ≤ i → i < 757260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 756760 500 = true)

theorem icsRange1836 : ∀ i, 757260 ≤ i → i < 757760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 757260 500 = true)

theorem icsRange1837 : ∀ i, 757760 ≤ i → i < 758260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 757760 500 = true)

theorem icsRange1838 : ∀ i, 758260 ≤ i → i < 758760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 758260 500 = true)

theorem icsSpan253 : ∀ i, 754260 ≤ i → i < 758760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h754760 : i < 754760
  · exact icsRange1830 i (by omega) h754760
  by_cases h755260 : i < 755260
  · exact icsRange1831 i (by omega) h755260
  by_cases h755760 : i < 755760
  · exact icsRange1832 i (by omega) h755760
  by_cases h756260 : i < 756260
  · exact icsRange1833 i (by omega) h756260
  by_cases h756760 : i < 756760
  · exact icsRange1834 i (by omega) h756760
  by_cases h757260 : i < 757260
  · exact icsRange1835 i (by omega) h757260
  by_cases h757760 : i < 757760
  · exact icsRange1836 i (by omega) h757760
  by_cases h758260 : i < 758260
  · exact icsRange1837 i (by omega) h758260
  exact icsRange1838 i (by omega) (by omega)

end Ant
