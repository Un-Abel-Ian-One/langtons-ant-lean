import LplCerts.ImpCases.Data

/-! Node checks 715975–720381 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1753 : ∀ i, 715975 ≤ i → i < 716382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 715975 407 = true)

theorem icsRange1754 : ∀ i, 716382 ≤ i → i < 716882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 716382 500 = true)

theorem icsRange1755 : ∀ i, 716882 ≤ i → i < 717382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 716882 500 = true)

theorem icsRange1756 : ∀ i, 717382 ≤ i → i < 717882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 717382 500 = true)

theorem icsRange1757 : ∀ i, 717882 ≤ i → i < 718382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 717882 500 = true)

theorem icsRange1758 : ∀ i, 718382 ≤ i → i < 718882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 718382 500 = true)

theorem icsRange1759 : ∀ i, 718882 ≤ i → i < 719382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 718882 500 = true)

theorem icsRange1760 : ∀ i, 719382 ≤ i → i < 719882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 719382 500 = true)

theorem icsRange1761 : ∀ i, 719882 ≤ i → i < 720382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 719882 500 = true)

theorem icsSpan244 : ∀ i, 715975 ≤ i → i < 720382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h716382 : i < 716382
  · exact icsRange1753 i (by omega) h716382
  by_cases h716882 : i < 716882
  · exact icsRange1754 i (by omega) h716882
  by_cases h717382 : i < 717382
  · exact icsRange1755 i (by omega) h717382
  by_cases h717882 : i < 717882
  · exact icsRange1756 i (by omega) h717882
  by_cases h718382 : i < 718382
  · exact icsRange1757 i (by omega) h718382
  by_cases h718882 : i < 718882
  · exact icsRange1758 i (by omega) h718882
  by_cases h719382 : i < 719382
  · exact icsRange1759 i (by omega) h719382
  by_cases h719882 : i < 719882
  · exact icsRange1760 i (by omega) h719882
  exact icsRange1761 i (by omega) (by omega)

end Ant
