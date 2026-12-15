import LplCerts.ImpCases.Data

/-! Node checks 10767–12386 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange125 : ∀ i, 10767 ≤ i → i < 10782 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10767 15 = true)

theorem icsRange126 : ∀ i, 10782 ≤ i → i < 11041 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 10782 259 = true)

theorem icsRange127 : ∀ i, 11041 ≤ i → i < 11461 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 11041 420 = true)

theorem icsRange128 : ∀ i, 11461 ≤ i → i < 11961 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 11461 500 = true)

theorem icsRange129 : ∀ i, 11961 ≤ i → i < 12387 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 11961 426 = true)

theorem icsSpan25 : ∀ i, 10767 ≤ i → i < 12387 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h10782 : i < 10782
  · exact icsRange125 i (by omega) h10782
  by_cases h11041 : i < 11041
  · exact icsRange126 i (by omega) h11041
  by_cases h11461 : i < 11461
  · exact icsRange127 i (by omega) h11461
  by_cases h11961 : i < 11961
  · exact icsRange128 i (by omega) h11961
  exact icsRange129 i (by omega) (by omega)

end Ant
