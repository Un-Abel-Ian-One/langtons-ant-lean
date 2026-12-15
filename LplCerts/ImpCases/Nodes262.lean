import LplCerts.ImpCases.Data

/-! Node checks 793260–797759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1908 : ∀ i, 793260 ≤ i → i < 793760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 793260 500 = true)

theorem icsRange1909 : ∀ i, 793760 ≤ i → i < 794260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 793760 500 = true)

theorem icsRange1910 : ∀ i, 794260 ≤ i → i < 794760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 794260 500 = true)

theorem icsRange1911 : ∀ i, 794760 ≤ i → i < 795260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 794760 500 = true)

theorem icsRange1912 : ∀ i, 795260 ≤ i → i < 795760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 795260 500 = true)

theorem icsRange1913 : ∀ i, 795760 ≤ i → i < 796260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 795760 500 = true)

theorem icsRange1914 : ∀ i, 796260 ≤ i → i < 796760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 796260 500 = true)

theorem icsRange1915 : ∀ i, 796760 ≤ i → i < 797260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 796760 500 = true)

theorem icsRange1916 : ∀ i, 797260 ≤ i → i < 797760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 797260 500 = true)

theorem icsSpan262 : ∀ i, 793260 ≤ i → i < 797760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h793760 : i < 793760
  · exact icsRange1908 i (by omega) h793760
  by_cases h794260 : i < 794260
  · exact icsRange1909 i (by omega) h794260
  by_cases h794760 : i < 794760
  · exact icsRange1910 i (by omega) h794760
  by_cases h795260 : i < 795260
  · exact icsRange1911 i (by omega) h795260
  by_cases h795760 : i < 795760
  · exact icsRange1912 i (by omega) h795760
  by_cases h796260 : i < 796260
  · exact icsRange1913 i (by omega) h796260
  by_cases h796760 : i < 796760
  · exact icsRange1914 i (by omega) h796760
  by_cases h797260 : i < 797260
  · exact icsRange1915 i (by omega) h797260
  exact icsRange1916 i (by omega) (by omega)

end Ant
