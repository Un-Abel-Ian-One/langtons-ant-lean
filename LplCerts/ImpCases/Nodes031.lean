import LplCerts.ImpCases.Data

/-! Node checks 17254–17638 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange155 : ∀ i, 17254 ≤ i → i < 17386 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17254 132 = true)

theorem icsRange156 : ∀ i, 17386 ≤ i → i < 17484 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17386 98 = true)

theorem icsRange157 : ∀ i, 17484 ≤ i → i < 17515 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17484 31 = true)

theorem icsRange158 : ∀ i, 17515 ≤ i → i < 17623 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17515 108 = true)

theorem icsRange159 : ∀ i, 17623 ≤ i → i < 17639 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17623 16 = true)

theorem icsSpan31 : ∀ i, 17254 ≤ i → i < 17639 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h17386 : i < 17386
  · exact icsRange155 i (by omega) h17386
  by_cases h17484 : i < 17484
  · exact icsRange156 i (by omega) h17484
  by_cases h17515 : i < 17515
  · exact icsRange157 i (by omega) h17515
  by_cases h17623 : i < 17623
  · exact icsRange158 i (by omega) h17623
  exact icsRange159 i (by omega) (by omega)

end Ant
