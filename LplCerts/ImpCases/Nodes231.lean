import LplCerts.ImpCases.Data

/-! Node checks 664310–669309 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1648 : ∀ i, 664310 ≤ i → i < 664810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 664310 500 = true)

theorem icsRange1649 : ∀ i, 664810 ≤ i → i < 665310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 664810 500 = true)

theorem icsRange1650 : ∀ i, 665310 ≤ i → i < 665810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 665310 500 = true)

theorem icsRange1651 : ∀ i, 665810 ≤ i → i < 666310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 665810 500 = true)

theorem icsRange1652 : ∀ i, 666310 ≤ i → i < 666810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 666310 500 = true)

theorem icsRange1653 : ∀ i, 666810 ≤ i → i < 667310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 666810 500 = true)

theorem icsRange1654 : ∀ i, 667310 ≤ i → i < 667810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 667310 500 = true)

theorem icsRange1655 : ∀ i, 667810 ≤ i → i < 668310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 667810 500 = true)

theorem icsRange1656 : ∀ i, 668310 ≤ i → i < 668810 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 668310 500 = true)

theorem icsRange1657 : ∀ i, 668810 ≤ i → i < 669310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 668810 500 = true)

theorem icsSpan231 : ∀ i, 664310 ≤ i → i < 669310 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h664810 : i < 664810
  · exact icsRange1648 i (by omega) h664810
  by_cases h665310 : i < 665310
  · exact icsRange1649 i (by omega) h665310
  by_cases h665810 : i < 665810
  · exact icsRange1650 i (by omega) h665810
  by_cases h666310 : i < 666310
  · exact icsRange1651 i (by omega) h666310
  by_cases h666810 : i < 666810
  · exact icsRange1652 i (by omega) h666810
  by_cases h667310 : i < 667310
  · exact icsRange1653 i (by omega) h667310
  by_cases h667810 : i < 667810
  · exact icsRange1654 i (by omega) h667810
  by_cases h668310 : i < 668310
  · exact icsRange1655 i (by omega) h668310
  by_cases h668810 : i < 668810
  · exact icsRange1656 i (by omega) h668810
  exact icsRange1657 i (by omega) (by omega)

end Ant
