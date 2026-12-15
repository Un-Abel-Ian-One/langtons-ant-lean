import LplCerts.ImpCases.Data

/-! Node checks 582529–586035 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1475 : ∀ i, 582529 ≤ i → i < 583029 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 582529 500 = true)

theorem icsRange1476 : ∀ i, 583029 ≤ i → i < 583529 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 583029 500 = true)

theorem icsRange1477 : ∀ i, 583529 ≤ i → i < 583960 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 583529 431 = true)

theorem icsRange1478 : ∀ i, 583960 ≤ i → i < 584036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 583960 76 = true)

theorem icsRange1479 : ∀ i, 584036 ≤ i → i < 584536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 584036 500 = true)

theorem icsRange1480 : ∀ i, 584536 ≤ i → i < 585036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 584536 500 = true)

theorem icsRange1481 : ∀ i, 585036 ≤ i → i < 585536 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 585036 500 = true)

theorem icsRange1482 : ∀ i, 585536 ≤ i → i < 586036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 585536 500 = true)

theorem icsSpan210 : ∀ i, 582529 ≤ i → i < 586036 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h583029 : i < 583029
  · exact icsRange1475 i (by omega) h583029
  by_cases h583529 : i < 583529
  · exact icsRange1476 i (by omega) h583529
  by_cases h583960 : i < 583960
  · exact icsRange1477 i (by omega) h583960
  by_cases h584036 : i < 584036
  · exact icsRange1478 i (by omega) h584036
  by_cases h584536 : i < 584536
  · exact icsRange1479 i (by omega) h584536
  by_cases h585036 : i < 585036
  · exact icsRange1480 i (by omega) h585036
  by_cases h585536 : i < 585536
  · exact icsRange1481 i (by omega) h585536
  exact icsRange1482 i (by omega) (by omega)

end Ant
