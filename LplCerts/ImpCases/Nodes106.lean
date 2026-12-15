import LplCerts.ImpCases.Data

/-! Node checks 179678–182608 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange619 : ∀ i, 179678 ≤ i → i < 179733 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179678 55 = true)

theorem icsRange620 : ∀ i, 179733 ≤ i → i < 179769 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179733 36 = true)

theorem icsRange621 : ∀ i, 179769 ≤ i → i < 180109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179769 340 = true)

theorem icsRange622 : ∀ i, 180109 ≤ i → i < 180609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 180109 500 = true)

theorem icsRange623 : ∀ i, 180609 ≤ i → i < 181109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 180609 500 = true)

theorem icsRange624 : ∀ i, 181109 ≤ i → i < 181609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 181109 500 = true)

theorem icsRange625 : ∀ i, 181609 ≤ i → i < 182109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 181609 500 = true)

theorem icsRange626 : ∀ i, 182109 ≤ i → i < 182609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 182109 500 = true)

theorem icsSpan106 : ∀ i, 179678 ≤ i → i < 182609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h179733 : i < 179733
  · exact icsRange619 i (by omega) h179733
  by_cases h179769 : i < 179769
  · exact icsRange620 i (by omega) h179769
  by_cases h180109 : i < 180109
  · exact icsRange621 i (by omega) h180109
  by_cases h180609 : i < 180609
  · exact icsRange622 i (by omega) h180609
  by_cases h181109 : i < 181109
  · exact icsRange623 i (by omega) h181109
  by_cases h181609 : i < 181609
  · exact icsRange624 i (by omega) h181609
  by_cases h182109 : i < 182109
  · exact icsRange625 i (by omega) h182109
  exact icsRange626 i (by omega) (by omega)

end Ant
