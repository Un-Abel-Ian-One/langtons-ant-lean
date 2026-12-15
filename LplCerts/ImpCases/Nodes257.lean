import LplCerts.ImpCases.Data

/-! Node checks 772260–776259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1866 : ∀ i, 772260 ≤ i → i < 772760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 772260 500 = true)

theorem icsRange1867 : ∀ i, 772760 ≤ i → i < 773260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 772760 500 = true)

theorem icsRange1868 : ∀ i, 773260 ≤ i → i < 773760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 773260 500 = true)

theorem icsRange1869 : ∀ i, 773760 ≤ i → i < 774260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 773760 500 = true)

theorem icsRange1870 : ∀ i, 774260 ≤ i → i < 774760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 774260 500 = true)

theorem icsRange1871 : ∀ i, 774760 ≤ i → i < 775260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 774760 500 = true)

theorem icsRange1872 : ∀ i, 775260 ≤ i → i < 775760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 775260 500 = true)

theorem icsRange1873 : ∀ i, 775760 ≤ i → i < 776260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 775760 500 = true)

theorem icsSpan257 : ∀ i, 772260 ≤ i → i < 776260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h772760 : i < 772760
  · exact icsRange1866 i (by omega) h772760
  by_cases h773260 : i < 773260
  · exact icsRange1867 i (by omega) h773260
  by_cases h773760 : i < 773760
  · exact icsRange1868 i (by omega) h773760
  by_cases h774260 : i < 774260
  · exact icsRange1869 i (by omega) h774260
  by_cases h774760 : i < 774760
  · exact icsRange1870 i (by omega) h774760
  by_cases h775260 : i < 775260
  · exact icsRange1871 i (by omega) h775260
  by_cases h775760 : i < 775760
  · exact icsRange1872 i (by omega) h775760
  exact icsRange1873 i (by omega) (by omega)

end Ant
