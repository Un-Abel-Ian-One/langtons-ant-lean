import LplCerts.ImpCases.Data

/-! Node checks 621–782 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange20 : ∀ i, 621 ≤ i → i < 656 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 621 35 = true)

theorem icsRange21 : ∀ i, 656 ≤ i → i < 675 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 656 19 = true)

theorem icsRange22 : ∀ i, 675 ≤ i → i < 717 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 675 42 = true)

theorem icsRange23 : ∀ i, 717 ≤ i → i < 745 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 717 28 = true)

theorem icsRange24 : ∀ i, 745 ≤ i → i < 783 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 745 38 = true)

theorem icsSpan4 : ∀ i, 621 ≤ i → i < 783 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h656 : i < 656
  · exact icsRange20 i (by omega) h656
  by_cases h675 : i < 675
  · exact icsRange21 i (by omega) h675
  by_cases h717 : i < 717
  · exact icsRange22 i (by omega) h717
  by_cases h745 : i < 745
  · exact icsRange23 i (by omega) h745
  exact icsRange24 i (by omega) (by omega)

end Ant
