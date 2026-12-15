import LplCerts.ImpCases.Data

/-! Node checks 1731–1938 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange40 : ∀ i, 1731 ≤ i → i < 1769 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1731 38 = true)

theorem icsRange41 : ∀ i, 1769 ≤ i → i < 1809 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1769 40 = true)

theorem icsRange42 : ∀ i, 1809 ≤ i → i < 1859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1809 50 = true)

theorem icsRange43 : ∀ i, 1859 ≤ i → i < 1913 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1859 54 = true)

theorem icsRange44 : ∀ i, 1913 ≤ i → i < 1939 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1913 26 = true)

theorem icsSpan8 : ∀ i, 1731 ≤ i → i < 1939 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h1769 : i < 1769
  · exact icsRange40 i (by omega) h1769
  by_cases h1809 : i < 1809
  · exact icsRange41 i (by omega) h1809
  by_cases h1859 : i < 1859
  · exact icsRange42 i (by omega) h1859
  by_cases h1913 : i < 1913
  · exact icsRange43 i (by omega) h1913
  exact icsRange44 i (by omega) (by omega)

end Ant
