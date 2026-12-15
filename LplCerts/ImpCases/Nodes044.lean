import LplCerts.ImpCases.Data

/-! Node checks 32571–32816 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange222 : ∀ i, 32571 ≤ i → i < 32629 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32571 58 = true)

theorem icsRange223 : ∀ i, 32629 ≤ i → i < 32709 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32629 80 = true)

theorem icsRange224 : ∀ i, 32709 ≤ i → i < 32770 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32709 61 = true)

theorem icsRange225 : ∀ i, 32770 ≤ i → i < 32802 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32770 32 = true)

theorem icsRange226 : ∀ i, 32802 ≤ i → i < 32817 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32802 15 = true)

theorem icsSpan44 : ∀ i, 32571 ≤ i → i < 32817 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h32629 : i < 32629
  · exact icsRange222 i (by omega) h32629
  by_cases h32709 : i < 32709
  · exact icsRange223 i (by omega) h32709
  by_cases h32770 : i < 32770
  · exact icsRange224 i (by omega) h32770
  by_cases h32802 : i < 32802
  · exact icsRange225 i (by omega) h32802
  exact icsRange226 i (by omega) (by omega)

end Ant
