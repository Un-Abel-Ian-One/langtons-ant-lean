import LplCerts.ImpCases.Data

/-! Node checks 178628–179677 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange614 : ∀ i, 178628 ≤ i → i < 178984 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 178628 356 = true)

theorem icsRange615 : ∀ i, 178984 ≤ i → i < 179141 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 178984 157 = true)

theorem icsRange616 : ∀ i, 179141 ≤ i → i < 179460 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179141 319 = true)

theorem icsRange617 : ∀ i, 179460 ≤ i → i < 179643 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179460 183 = true)

theorem icsRange618 : ∀ i, 179643 ≤ i → i < 179678 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 179643 35 = true)

theorem icsSpan105 : ∀ i, 178628 ≤ i → i < 179678 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h178984 : i < 178984
  · exact icsRange614 i (by omega) h178984
  by_cases h179141 : i < 179141
  · exact icsRange615 i (by omega) h179141
  by_cases h179460 : i < 179460
  · exact icsRange616 i (by omega) h179460
  by_cases h179643 : i < 179643
  · exact icsRange617 i (by omega) h179643
  exact icsRange618 i (by omega) (by omega)

end Ant
