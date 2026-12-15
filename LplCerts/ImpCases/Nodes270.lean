import LplCerts.ImpCases.Data

/-! Node checks 827760–831759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1977 : ∀ i, 827760 ≤ i → i < 828260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 827760 500 = true)

theorem icsRange1978 : ∀ i, 828260 ≤ i → i < 828760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 828260 500 = true)

theorem icsRange1979 : ∀ i, 828760 ≤ i → i < 829260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 828760 500 = true)

theorem icsRange1980 : ∀ i, 829260 ≤ i → i < 829760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 829260 500 = true)

theorem icsRange1981 : ∀ i, 829760 ≤ i → i < 830260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 829760 500 = true)

theorem icsRange1982 : ∀ i, 830260 ≤ i → i < 830760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 830260 500 = true)

theorem icsRange1983 : ∀ i, 830760 ≤ i → i < 831260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 830760 500 = true)

theorem icsRange1984 : ∀ i, 831260 ≤ i → i < 831760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 831260 500 = true)

theorem icsSpan270 : ∀ i, 827760 ≤ i → i < 831760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h828260 : i < 828260
  · exact icsRange1977 i (by omega) h828260
  by_cases h828760 : i < 828760
  · exact icsRange1978 i (by omega) h828760
  by_cases h829260 : i < 829260
  · exact icsRange1979 i (by omega) h829260
  by_cases h829760 : i < 829760
  · exact icsRange1980 i (by omega) h829760
  by_cases h830260 : i < 830260
  · exact icsRange1981 i (by omega) h830260
  by_cases h830760 : i < 830760
  · exact icsRange1982 i (by omega) h830760
  by_cases h831260 : i < 831260
  · exact icsRange1983 i (by omega) h831260
  exact icsRange1984 i (by omega) (by omega)

end Ant
