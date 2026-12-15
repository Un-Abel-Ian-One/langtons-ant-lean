import LplCerts.ImpCases.Data

/-! Node checks 692543–696380 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1705 : ∀ i, 692543 ≤ i → i < 693043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 692543 500 = true)

theorem icsRange1706 : ∀ i, 693043 ≤ i → i < 693543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 693043 500 = true)

theorem icsRange1707 : ∀ i, 693543 ≤ i → i < 694043 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 693543 500 = true)

theorem icsRange1708 : ∀ i, 694043 ≤ i → i < 694543 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 694043 500 = true)

theorem icsRange1709 : ∀ i, 694543 ≤ i → i < 694881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 694543 338 = true)

theorem icsRange1710 : ∀ i, 694881 ≤ i → i < 695381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 694881 500 = true)

theorem icsRange1711 : ∀ i, 695381 ≤ i → i < 695881 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 695381 500 = true)

theorem icsRange1712 : ∀ i, 695881 ≤ i → i < 696381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 695881 500 = true)

theorem icsSpan238 : ∀ i, 692543 ≤ i → i < 696381 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h693043 : i < 693043
  · exact icsRange1705 i (by omega) h693043
  by_cases h693543 : i < 693543
  · exact icsRange1706 i (by omega) h693543
  by_cases h694043 : i < 694043
  · exact icsRange1707 i (by omega) h694043
  by_cases h694543 : i < 694543
  · exact icsRange1708 i (by omega) h694543
  by_cases h694881 : i < 694881
  · exact icsRange1709 i (by omega) h694881
  by_cases h695381 : i < 695381
  · exact icsRange1710 i (by omega) h695381
  by_cases h695881 : i < 695881
  · exact icsRange1711 i (by omega) h695881
  exact icsRange1712 i (by omega) (by omega)

end Ant
