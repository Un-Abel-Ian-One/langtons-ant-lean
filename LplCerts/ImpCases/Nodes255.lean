import LplCerts.ImpCases.Data

/-! Node checks 763260–767759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1848 : ∀ i, 763260 ≤ i → i < 763760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 763260 500 = true)

theorem icsRange1849 : ∀ i, 763760 ≤ i → i < 764260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 763760 500 = true)

theorem icsRange1850 : ∀ i, 764260 ≤ i → i < 764760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 764260 500 = true)

theorem icsRange1851 : ∀ i, 764760 ≤ i → i < 765260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 764760 500 = true)

theorem icsRange1852 : ∀ i, 765260 ≤ i → i < 765760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 765260 500 = true)

theorem icsRange1853 : ∀ i, 765760 ≤ i → i < 766260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 765760 500 = true)

theorem icsRange1854 : ∀ i, 766260 ≤ i → i < 766760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 766260 500 = true)

theorem icsRange1855 : ∀ i, 766760 ≤ i → i < 767260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 766760 500 = true)

theorem icsRange1856 : ∀ i, 767260 ≤ i → i < 767760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 767260 500 = true)

theorem icsSpan255 : ∀ i, 763260 ≤ i → i < 767760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h763760 : i < 763760
  · exact icsRange1848 i (by omega) h763760
  by_cases h764260 : i < 764260
  · exact icsRange1849 i (by omega) h764260
  by_cases h764760 : i < 764760
  · exact icsRange1850 i (by omega) h764760
  by_cases h765260 : i < 765260
  · exact icsRange1851 i (by omega) h765260
  by_cases h765760 : i < 765760
  · exact icsRange1852 i (by omega) h765760
  by_cases h766260 : i < 766260
  · exact icsRange1853 i (by omega) h766260
  by_cases h766760 : i < 766760
  · exact icsRange1854 i (by omega) h766760
  by_cases h767260 : i < 767260
  · exact icsRange1855 i (by omega) h767260
  exact icsRange1856 i (by omega) (by omega)

end Ant
