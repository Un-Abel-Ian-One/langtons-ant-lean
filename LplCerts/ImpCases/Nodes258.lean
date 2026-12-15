import LplCerts.ImpCases.Data

/-! Node checks 776260–780259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1874 : ∀ i, 776260 ≤ i → i < 776760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 776260 500 = true)

theorem icsRange1875 : ∀ i, 776760 ≤ i → i < 777260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 776760 500 = true)

theorem icsRange1876 : ∀ i, 777260 ≤ i → i < 777760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 777260 500 = true)

theorem icsRange1877 : ∀ i, 777760 ≤ i → i < 778260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 777760 500 = true)

theorem icsRange1878 : ∀ i, 778260 ≤ i → i < 778760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 778260 500 = true)

theorem icsRange1879 : ∀ i, 778760 ≤ i → i < 779260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 778760 500 = true)

theorem icsRange1880 : ∀ i, 779260 ≤ i → i < 779760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 779260 500 = true)

theorem icsRange1881 : ∀ i, 779760 ≤ i → i < 780260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 779760 500 = true)

theorem icsSpan258 : ∀ i, 776260 ≤ i → i < 780260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h776760 : i < 776760
  · exact icsRange1874 i (by omega) h776760
  by_cases h777260 : i < 777260
  · exact icsRange1875 i (by omega) h777260
  by_cases h777760 : i < 777760
  · exact icsRange1876 i (by omega) h777760
  by_cases h778260 : i < 778260
  · exact icsRange1877 i (by omega) h778260
  by_cases h778760 : i < 778760
  · exact icsRange1878 i (by omega) h778760
  by_cases h779260 : i < 779260
  · exact icsRange1879 i (by omega) h779260
  by_cases h779760 : i < 779760
  · exact icsRange1880 i (by omega) h779760
  exact icsRange1881 i (by omega) (by omega)

end Ant
