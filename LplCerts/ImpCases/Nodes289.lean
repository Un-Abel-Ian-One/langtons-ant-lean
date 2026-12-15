import LplCerts.ImpCases.Data

/-! Node checks 901260–904759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2124 : ∀ i, 901260 ≤ i → i < 901760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 901260 500 = true)

theorem icsRange2125 : ∀ i, 901760 ≤ i → i < 902260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 901760 500 = true)

theorem icsRange2126 : ∀ i, 902260 ≤ i → i < 902760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 902260 500 = true)

theorem icsRange2127 : ∀ i, 902760 ≤ i → i < 903260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 902760 500 = true)

theorem icsRange2128 : ∀ i, 903260 ≤ i → i < 903760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 903260 500 = true)

theorem icsRange2129 : ∀ i, 903760 ≤ i → i < 904260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 903760 500 = true)

theorem icsRange2130 : ∀ i, 904260 ≤ i → i < 904760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 904260 500 = true)

theorem icsSpan289 : ∀ i, 901260 ≤ i → i < 904760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h901760 : i < 901760
  · exact icsRange2124 i (by omega) h901760
  by_cases h902260 : i < 902260
  · exact icsRange2125 i (by omega) h902260
  by_cases h902760 : i < 902760
  · exact icsRange2126 i (by omega) h902760
  by_cases h903260 : i < 903260
  · exact icsRange2127 i (by omega) h903260
  by_cases h903760 : i < 903760
  · exact icsRange2128 i (by omega) h903760
  by_cases h904260 : i < 904260
  · exact icsRange2129 i (by omega) h904260
  exact icsRange2130 i (by omega) (by omega)

end Ant
