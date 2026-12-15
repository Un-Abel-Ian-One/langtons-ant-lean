import LplCerts.ImpCases.Data

/-! Node checks 602663–606322 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1517 : ∀ i, 602663 ≤ i → i < 603163 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 602663 500 = true)

theorem icsRange1518 : ∀ i, 603163 ≤ i → i < 603663 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 603163 500 = true)

theorem icsRange1519 : ∀ i, 603663 ≤ i → i < 603823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 603663 160 = true)

theorem icsRange1520 : ∀ i, 603823 ≤ i → i < 604323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 603823 500 = true)

theorem icsRange1521 : ∀ i, 604323 ≤ i → i < 604823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 604323 500 = true)

theorem icsRange1522 : ∀ i, 604823 ≤ i → i < 605323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 604823 500 = true)

theorem icsRange1523 : ∀ i, 605323 ≤ i → i < 605823 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 605323 500 = true)

theorem icsRange1524 : ∀ i, 605823 ≤ i → i < 606323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 605823 500 = true)

theorem icsSpan215 : ∀ i, 602663 ≤ i → i < 606323 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h603163 : i < 603163
  · exact icsRange1517 i (by omega) h603163
  by_cases h603663 : i < 603663
  · exact icsRange1518 i (by omega) h603663
  by_cases h603823 : i < 603823
  · exact icsRange1519 i (by omega) h603823
  by_cases h604323 : i < 604323
  · exact icsRange1520 i (by omega) h604323
  by_cases h604823 : i < 604823
  · exact icsRange1521 i (by omega) h604823
  by_cases h605323 : i < 605323
  · exact icsRange1522 i (by omega) h605323
  by_cases h605823 : i < 605823
  · exact icsRange1523 i (by omega) h605823
  exact icsRange1524 i (by omega) (by omega)

end Ant
