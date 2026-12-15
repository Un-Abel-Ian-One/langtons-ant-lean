import LplCerts.ImpCases.Data

/-! Node checks 100197–102475 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange425 : ∀ i, 100197 ≤ i → i < 100697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 100197 500 = true)

theorem icsRange426 : ∀ i, 100697 ≤ i → i < 101197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 100697 500 = true)

theorem icsRange427 : ∀ i, 101197 ≤ i → i < 101697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 101197 500 = true)

theorem icsRange428 : ∀ i, 101697 ≤ i → i < 102125 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 101697 428 = true)

theorem icsRange429 : ∀ i, 102125 ≤ i → i < 102476 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 102125 351 = true)

theorem icsSpan78 : ∀ i, 100197 ≤ i → i < 102476 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h100697 : i < 100697
  · exact icsRange425 i (by omega) h100697
  by_cases h101197 : i < 101197
  · exact icsRange426 i (by omega) h101197
  by_cases h101697 : i < 101697
  · exact icsRange427 i (by omega) h101697
  by_cases h102125 : i < 102125
  · exact icsRange428 i (by omega) h102125
  exact icsRange429 i (by omega) (by omega)

end Ant
