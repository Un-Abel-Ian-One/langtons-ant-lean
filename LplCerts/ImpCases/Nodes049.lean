import LplCerts.ImpCases.Data

/-! Node checks 39466–39838 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange249 : ∀ i, 39466 ≤ i → i < 39479 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39466 13 = true)

theorem icsRange250 : ∀ i, 39479 ≤ i → i < 39493 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39479 14 = true)

theorem icsRange251 : ∀ i, 39493 ≤ i → i < 39522 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39493 29 = true)

theorem icsRange252 : ∀ i, 39522 ≤ i → i < 39552 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39522 30 = true)

theorem icsRange253 : ∀ i, 39552 ≤ i → i < 39839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39552 287 = true)

theorem icsSpan49 : ∀ i, 39466 ≤ i → i < 39839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h39479 : i < 39479
  · exact icsRange249 i (by omega) h39479
  by_cases h39493 : i < 39493
  · exact icsRange250 i (by omega) h39493
  by_cases h39522 : i < 39522
  · exact icsRange251 i (by omega) h39522
  by_cases h39552 : i < 39552
  · exact icsRange252 i (by omega) h39552
  exact icsRange253 i (by omega) (by omega)

end Ant
