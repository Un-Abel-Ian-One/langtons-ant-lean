import LplCerts.ImpCases.Data

/-! Node checks 780260–784259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1882 : ∀ i, 780260 ≤ i → i < 780760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 780260 500 = true)

theorem icsRange1883 : ∀ i, 780760 ≤ i → i < 781260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 780760 500 = true)

theorem icsRange1884 : ∀ i, 781260 ≤ i → i < 781760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 781260 500 = true)

theorem icsRange1885 : ∀ i, 781760 ≤ i → i < 782260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 781760 500 = true)

theorem icsRange1886 : ∀ i, 782260 ≤ i → i < 782760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 782260 500 = true)

theorem icsRange1887 : ∀ i, 782760 ≤ i → i < 783260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 782760 500 = true)

theorem icsRange1888 : ∀ i, 783260 ≤ i → i < 783760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 783260 500 = true)

theorem icsRange1889 : ∀ i, 783760 ≤ i → i < 784260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 783760 500 = true)

theorem icsSpan259 : ∀ i, 780260 ≤ i → i < 784260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h780760 : i < 780760
  · exact icsRange1882 i (by omega) h780760
  by_cases h781260 : i < 781260
  · exact icsRange1883 i (by omega) h781260
  by_cases h781760 : i < 781760
  · exact icsRange1884 i (by omega) h781760
  by_cases h782260 : i < 782260
  · exact icsRange1885 i (by omega) h782260
  by_cases h782760 : i < 782760
  · exact icsRange1886 i (by omega) h782760
  by_cases h783260 : i < 783260
  · exact icsRange1887 i (by omega) h783260
  by_cases h783760 : i < 783760
  · exact icsRange1888 i (by omega) h783760
  exact icsRange1889 i (by omega) (by omega)

end Ant
