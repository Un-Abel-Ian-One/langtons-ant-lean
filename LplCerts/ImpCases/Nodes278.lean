import LplCerts.ImpCases.Data

/-! Node checks 859760–863759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2041 : ∀ i, 859760 ≤ i → i < 860260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 859760 500 = true)

theorem icsRange2042 : ∀ i, 860260 ≤ i → i < 860760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 860260 500 = true)

theorem icsRange2043 : ∀ i, 860760 ≤ i → i < 861260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 860760 500 = true)

theorem icsRange2044 : ∀ i, 861260 ≤ i → i < 861760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 861260 500 = true)

theorem icsRange2045 : ∀ i, 861760 ≤ i → i < 862260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 861760 500 = true)

theorem icsRange2046 : ∀ i, 862260 ≤ i → i < 862760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 862260 500 = true)

theorem icsRange2047 : ∀ i, 862760 ≤ i → i < 863260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 862760 500 = true)

theorem icsRange2048 : ∀ i, 863260 ≤ i → i < 863760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 863260 500 = true)

theorem icsSpan278 : ∀ i, 859760 ≤ i → i < 863760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h860260 : i < 860260
  · exact icsRange2041 i (by omega) h860260
  by_cases h860760 : i < 860760
  · exact icsRange2042 i (by omega) h860760
  by_cases h861260 : i < 861260
  · exact icsRange2043 i (by omega) h861260
  by_cases h861760 : i < 861760
  · exact icsRange2044 i (by omega) h861760
  by_cases h862260 : i < 862260
  · exact icsRange2045 i (by omega) h862260
  by_cases h862760 : i < 862760
  · exact icsRange2046 i (by omega) h862760
  by_cases h863260 : i < 863260
  · exact icsRange2047 i (by omega) h863260
  exact icsRange2048 i (by omega) (by omega)

end Ant
