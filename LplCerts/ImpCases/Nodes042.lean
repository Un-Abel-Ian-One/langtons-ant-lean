import LplCerts.ImpCases.Data

/-! Node checks 29800–31808 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange212 : ∀ i, 29800 ≤ i → i < 30226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 29800 426 = true)

theorem icsRange213 : ∀ i, 30226 ≤ i → i < 30726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 30226 500 = true)

theorem icsRange214 : ∀ i, 30726 ≤ i → i < 31110 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 30726 384 = true)

theorem icsRange215 : ∀ i, 31110 ≤ i → i < 31568 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 31110 458 = true)

theorem icsRange216 : ∀ i, 31568 ≤ i → i < 31809 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 31568 241 = true)

theorem icsSpan42 : ∀ i, 29800 ≤ i → i < 31809 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h30226 : i < 30226
  · exact icsRange212 i (by omega) h30226
  by_cases h30726 : i < 30726
  · exact icsRange213 i (by omega) h30726
  by_cases h31110 : i < 31110
  · exact icsRange214 i (by omega) h31110
  by_cases h31568 : i < 31568
  · exact icsRange215 i (by omega) h31568
  exact icsRange216 i (by omega) (by omega)

end Ant
