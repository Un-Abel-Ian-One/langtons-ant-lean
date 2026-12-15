import LplCerts.ImpCases.Data

/-! Node checks 823760–827759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1969 : ∀ i, 823760 ≤ i → i < 824260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 823760 500 = true)

theorem icsRange1970 : ∀ i, 824260 ≤ i → i < 824760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 824260 500 = true)

theorem icsRange1971 : ∀ i, 824760 ≤ i → i < 825260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 824760 500 = true)

theorem icsRange1972 : ∀ i, 825260 ≤ i → i < 825760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 825260 500 = true)

theorem icsRange1973 : ∀ i, 825760 ≤ i → i < 826260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 825760 500 = true)

theorem icsRange1974 : ∀ i, 826260 ≤ i → i < 826760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 826260 500 = true)

theorem icsRange1975 : ∀ i, 826760 ≤ i → i < 827260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 826760 500 = true)

theorem icsRange1976 : ∀ i, 827260 ≤ i → i < 827760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 827260 500 = true)

theorem icsSpan269 : ∀ i, 823760 ≤ i → i < 827760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h824260 : i < 824260
  · exact icsRange1969 i (by omega) h824260
  by_cases h824760 : i < 824760
  · exact icsRange1970 i (by omega) h824760
  by_cases h825260 : i < 825260
  · exact icsRange1971 i (by omega) h825260
  by_cases h825760 : i < 825760
  · exact icsRange1972 i (by omega) h825760
  by_cases h826260 : i < 826260
  · exact icsRange1973 i (by omega) h826260
  by_cases h826760 : i < 826760
  · exact icsRange1974 i (by omega) h826760
  by_cases h827260 : i < 827260
  · exact icsRange1975 i (by omega) h827260
  exact icsRange1976 i (by omega) (by omega)

end Ant
