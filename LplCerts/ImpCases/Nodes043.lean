import LplCerts.ImpCases.Data

/-! Node checks 31809–32570 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange217 : ∀ i, 31809 ≤ i → i < 32016 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 31809 207 = true)

theorem icsRange218 : ∀ i, 32016 ≤ i → i < 32118 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32016 102 = true)

theorem icsRange219 : ∀ i, 32118 ≤ i → i < 32419 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32118 301 = true)

theorem icsRange220 : ∀ i, 32419 ≤ i → i < 32504 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32419 85 = true)

theorem icsRange221 : ∀ i, 32504 ≤ i → i < 32571 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32504 67 = true)

theorem icsSpan43 : ∀ i, 31809 ≤ i → i < 32571 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h32016 : i < 32016
  · exact icsRange217 i (by omega) h32016
  by_cases h32118 : i < 32118
  · exact icsRange218 i (by omega) h32118
  by_cases h32419 : i < 32419
  · exact icsRange219 i (by omega) h32419
  by_cases h32504 : i < 32504
  · exact icsRange220 i (by omega) h32504
  exact icsRange221 i (by omega) (by omega)

end Ant
