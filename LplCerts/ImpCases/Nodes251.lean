import LplCerts.ImpCases.Data

/-! Node checks 745760–750259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1813 : ∀ i, 745760 ≤ i → i < 746260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 745760 500 = true)

theorem icsRange1814 : ∀ i, 746260 ≤ i → i < 746760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 746260 500 = true)

theorem icsRange1815 : ∀ i, 746760 ≤ i → i < 747260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 746760 500 = true)

theorem icsRange1816 : ∀ i, 747260 ≤ i → i < 747760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 747260 500 = true)

theorem icsRange1817 : ∀ i, 747760 ≤ i → i < 748260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 747760 500 = true)

theorem icsRange1818 : ∀ i, 748260 ≤ i → i < 748760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 748260 500 = true)

theorem icsRange1819 : ∀ i, 748760 ≤ i → i < 749260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 748760 500 = true)

theorem icsRange1820 : ∀ i, 749260 ≤ i → i < 749760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 749260 500 = true)

theorem icsRange1821 : ∀ i, 749760 ≤ i → i < 750260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 749760 500 = true)

theorem icsSpan251 : ∀ i, 745760 ≤ i → i < 750260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h746260 : i < 746260
  · exact icsRange1813 i (by omega) h746260
  by_cases h746760 : i < 746760
  · exact icsRange1814 i (by omega) h746760
  by_cases h747260 : i < 747260
  · exact icsRange1815 i (by omega) h747260
  by_cases h747760 : i < 747760
  · exact icsRange1816 i (by omega) h747760
  by_cases h748260 : i < 748260
  · exact icsRange1817 i (by omega) h748260
  by_cases h748760 : i < 748760
  · exact icsRange1818 i (by omega) h748760
  by_cases h749260 : i < 749260
  · exact icsRange1819 i (by omega) h749260
  by_cases h749760 : i < 749760
  · exact icsRange1820 i (by omega) h749760
  exact icsRange1821 i (by omega) (by omega)

end Ant
