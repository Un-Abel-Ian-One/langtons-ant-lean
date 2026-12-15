import LplCerts.ImpCases.Data

/-! Node checks 732760–737259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1787 : ∀ i, 732760 ≤ i → i < 733260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 732760 500 = true)

theorem icsRange1788 : ∀ i, 733260 ≤ i → i < 733760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 733260 500 = true)

theorem icsRange1789 : ∀ i, 733760 ≤ i → i < 734260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 733760 500 = true)

theorem icsRange1790 : ∀ i, 734260 ≤ i → i < 734760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 734260 500 = true)

theorem icsRange1791 : ∀ i, 734760 ≤ i → i < 735260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 734760 500 = true)

theorem icsRange1792 : ∀ i, 735260 ≤ i → i < 735760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 735260 500 = true)

theorem icsRange1793 : ∀ i, 735760 ≤ i → i < 736260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 735760 500 = true)

theorem icsRange1794 : ∀ i, 736260 ≤ i → i < 736760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 736260 500 = true)

theorem icsRange1795 : ∀ i, 736760 ≤ i → i < 737260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 736760 500 = true)

theorem icsSpan248 : ∀ i, 732760 ≤ i → i < 737260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h733260 : i < 733260
  · exact icsRange1787 i (by omega) h733260
  by_cases h733760 : i < 733760
  · exact icsRange1788 i (by omega) h733760
  by_cases h734260 : i < 734260
  · exact icsRange1789 i (by omega) h734260
  by_cases h734760 : i < 734760
  · exact icsRange1790 i (by omega) h734760
  by_cases h735260 : i < 735260
  · exact icsRange1791 i (by omega) h735260
  by_cases h735760 : i < 735760
  · exact icsRange1792 i (by omega) h735760
  by_cases h736260 : i < 736260
  · exact icsRange1793 i (by omega) h736260
  by_cases h736760 : i < 736760
  · exact icsRange1794 i (by omega) h736760
  exact icsRange1795 i (by omega) (by omega)

end Ant
