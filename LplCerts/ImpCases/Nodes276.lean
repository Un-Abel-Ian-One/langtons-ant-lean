import LplCerts.ImpCases.Data

/-! Node checks 851760–855759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2025 : ∀ i, 851760 ≤ i → i < 852260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 851760 500 = true)

theorem icsRange2026 : ∀ i, 852260 ≤ i → i < 852760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 852260 500 = true)

theorem icsRange2027 : ∀ i, 852760 ≤ i → i < 853260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 852760 500 = true)

theorem icsRange2028 : ∀ i, 853260 ≤ i → i < 853760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 853260 500 = true)

theorem icsRange2029 : ∀ i, 853760 ≤ i → i < 854260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 853760 500 = true)

theorem icsRange2030 : ∀ i, 854260 ≤ i → i < 854760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 854260 500 = true)

theorem icsRange2031 : ∀ i, 854760 ≤ i → i < 855260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 854760 500 = true)

theorem icsRange2032 : ∀ i, 855260 ≤ i → i < 855760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 855260 500 = true)

theorem icsSpan276 : ∀ i, 851760 ≤ i → i < 855760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h852260 : i < 852260
  · exact icsRange2025 i (by omega) h852260
  by_cases h852760 : i < 852760
  · exact icsRange2026 i (by omega) h852760
  by_cases h853260 : i < 853260
  · exact icsRange2027 i (by omega) h853260
  by_cases h853760 : i < 853760
  · exact icsRange2028 i (by omega) h853760
  by_cases h854260 : i < 854260
  · exact icsRange2029 i (by omega) h854260
  by_cases h854760 : i < 854760
  · exact icsRange2030 i (by omega) h854760
  by_cases h855260 : i < 855260
  · exact icsRange2031 i (by omega) h855260
  exact icsRange2032 i (by omega) (by omega)

end Ant
