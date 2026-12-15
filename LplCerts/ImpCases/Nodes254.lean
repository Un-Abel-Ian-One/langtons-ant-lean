import LplCerts.ImpCases.Data

/-! Node checks 758760–763259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1839 : ∀ i, 758760 ≤ i → i < 759260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 758760 500 = true)

theorem icsRange1840 : ∀ i, 759260 ≤ i → i < 759760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 759260 500 = true)

theorem icsRange1841 : ∀ i, 759760 ≤ i → i < 760260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 759760 500 = true)

theorem icsRange1842 : ∀ i, 760260 ≤ i → i < 760760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 760260 500 = true)

theorem icsRange1843 : ∀ i, 760760 ≤ i → i < 761260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 760760 500 = true)

theorem icsRange1844 : ∀ i, 761260 ≤ i → i < 761760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 761260 500 = true)

theorem icsRange1845 : ∀ i, 761760 ≤ i → i < 762260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 761760 500 = true)

theorem icsRange1846 : ∀ i, 762260 ≤ i → i < 762760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 762260 500 = true)

theorem icsRange1847 : ∀ i, 762760 ≤ i → i < 763260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 762760 500 = true)

theorem icsSpan254 : ∀ i, 758760 ≤ i → i < 763260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h759260 : i < 759260
  · exact icsRange1839 i (by omega) h759260
  by_cases h759760 : i < 759760
  · exact icsRange1840 i (by omega) h759760
  by_cases h760260 : i < 760260
  · exact icsRange1841 i (by omega) h760260
  by_cases h760760 : i < 760760
  · exact icsRange1842 i (by omega) h760760
  by_cases h761260 : i < 761260
  · exact icsRange1843 i (by omega) h761260
  by_cases h761760 : i < 761760
  · exact icsRange1844 i (by omega) h761760
  by_cases h762260 : i < 762260
  · exact icsRange1845 i (by omega) h762260
  by_cases h762760 : i < 762760
  · exact icsRange1846 i (by omega) h762760
  exact icsRange1847 i (by omega) (by omega)

end Ant
