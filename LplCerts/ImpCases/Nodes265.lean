import LplCerts.ImpCases.Data

/-! Node checks 806260–810259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1934 : ∀ i, 806260 ≤ i → i < 806760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 806260 500 = true)

theorem icsRange1935 : ∀ i, 806760 ≤ i → i < 807260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 806760 500 = true)

theorem icsRange1936 : ∀ i, 807260 ≤ i → i < 807760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 807260 500 = true)

theorem icsRange1937 : ∀ i, 807760 ≤ i → i < 808260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 807760 500 = true)

theorem icsRange1938 : ∀ i, 808260 ≤ i → i < 808760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 808260 500 = true)

theorem icsRange1939 : ∀ i, 808760 ≤ i → i < 809260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 808760 500 = true)

theorem icsRange1940 : ∀ i, 809260 ≤ i → i < 809760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 809260 500 = true)

theorem icsRange1941 : ∀ i, 809760 ≤ i → i < 810260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 809760 500 = true)

theorem icsSpan265 : ∀ i, 806260 ≤ i → i < 810260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h806760 : i < 806760
  · exact icsRange1934 i (by omega) h806760
  by_cases h807260 : i < 807260
  · exact icsRange1935 i (by omega) h807260
  by_cases h807760 : i < 807760
  · exact icsRange1936 i (by omega) h807760
  by_cases h808260 : i < 808260
  · exact icsRange1937 i (by omega) h808260
  by_cases h808760 : i < 808760
  · exact icsRange1938 i (by omega) h808760
  by_cases h809260 : i < 809260
  · exact icsRange1939 i (by omega) h809260
  by_cases h809760 : i < 809760
  · exact icsRange1940 i (by omega) h809760
  exact icsRange1941 i (by omega) (by omega)

end Ant
