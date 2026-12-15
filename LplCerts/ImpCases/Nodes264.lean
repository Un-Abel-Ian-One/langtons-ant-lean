import LplCerts.ImpCases.Data

/-! Node checks 801760–806259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1925 : ∀ i, 801760 ≤ i → i < 802260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 801760 500 = true)

theorem icsRange1926 : ∀ i, 802260 ≤ i → i < 802760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 802260 500 = true)

theorem icsRange1927 : ∀ i, 802760 ≤ i → i < 803260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 802760 500 = true)

theorem icsRange1928 : ∀ i, 803260 ≤ i → i < 803760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 803260 500 = true)

theorem icsRange1929 : ∀ i, 803760 ≤ i → i < 804260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 803760 500 = true)

theorem icsRange1930 : ∀ i, 804260 ≤ i → i < 804760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 804260 500 = true)

theorem icsRange1931 : ∀ i, 804760 ≤ i → i < 805260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 804760 500 = true)

theorem icsRange1932 : ∀ i, 805260 ≤ i → i < 805760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 805260 500 = true)

theorem icsRange1933 : ∀ i, 805760 ≤ i → i < 806260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 805760 500 = true)

theorem icsSpan264 : ∀ i, 801760 ≤ i → i < 806260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h802260 : i < 802260
  · exact icsRange1925 i (by omega) h802260
  by_cases h802760 : i < 802760
  · exact icsRange1926 i (by omega) h802760
  by_cases h803260 : i < 803260
  · exact icsRange1927 i (by omega) h803260
  by_cases h803760 : i < 803760
  · exact icsRange1928 i (by omega) h803760
  by_cases h804260 : i < 804260
  · exact icsRange1929 i (by omega) h804260
  by_cases h804760 : i < 804760
  · exact icsRange1930 i (by omega) h804760
  by_cases h805260 : i < 805260
  · exact icsRange1931 i (by omega) h805260
  by_cases h805760 : i < 805760
  · exact icsRange1932 i (by omega) h805760
  exact icsRange1933 i (by omega) (by omega)

end Ant
