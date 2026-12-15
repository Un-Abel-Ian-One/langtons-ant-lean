import LplCerts.ImpCases.Data

/-! Node checks 264726–265630 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange810 : ∀ i, 264726 ≤ i → i < 265226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 264726 500 = true)

theorem icsRange811 : ∀ i, 265226 ≤ i → i < 265355 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 265226 129 = true)

theorem icsRange812 : ∀ i, 265355 ≤ i → i < 265486 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 265355 131 = true)

theorem icsRange813 : ∀ i, 265486 ≤ i → i < 265537 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 265486 51 = true)

theorem icsRange814 : ∀ i, 265537 ≤ i → i < 265631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 265537 94 = true)

theorem icsSpan131 : ∀ i, 264726 ≤ i → i < 265631 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h265226 : i < 265226
  · exact icsRange810 i (by omega) h265226
  by_cases h265355 : i < 265355
  · exact icsRange811 i (by omega) h265355
  by_cases h265486 : i < 265486
  · exact icsRange812 i (by omega) h265486
  by_cases h265537 : i < 265537
  · exact icsRange813 i (by omega) h265537
  exact icsRange814 i (by omega) (by omega)

end Ant
