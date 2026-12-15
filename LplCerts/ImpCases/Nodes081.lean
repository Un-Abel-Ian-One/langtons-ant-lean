import LplCerts.ImpCases.Data

/-! Node checks 106084–110583 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange443 : ∀ i, 106084 ≤ i → i < 106584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 106084 500 = true)

theorem icsRange444 : ∀ i, 106584 ≤ i → i < 107084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 106584 500 = true)

theorem icsRange445 : ∀ i, 107084 ≤ i → i < 107584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 107084 500 = true)

theorem icsRange446 : ∀ i, 107584 ≤ i → i < 108084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 107584 500 = true)

theorem icsRange447 : ∀ i, 108084 ≤ i → i < 108584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 108084 500 = true)

theorem icsRange448 : ∀ i, 108584 ≤ i → i < 109084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 108584 500 = true)

theorem icsRange449 : ∀ i, 109084 ≤ i → i < 109584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 109084 500 = true)

theorem icsRange450 : ∀ i, 109584 ≤ i → i < 110084 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 109584 500 = true)

theorem icsRange451 : ∀ i, 110084 ≤ i → i < 110584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 110084 500 = true)

theorem icsSpan81 : ∀ i, 106084 ≤ i → i < 110584 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h106584 : i < 106584
  · exact icsRange443 i (by omega) h106584
  by_cases h107084 : i < 107084
  · exact icsRange444 i (by omega) h107084
  by_cases h107584 : i < 107584
  · exact icsRange445 i (by omega) h107584
  by_cases h108084 : i < 108084
  · exact icsRange446 i (by omega) h108084
  by_cases h108584 : i < 108584
  · exact icsRange447 i (by omega) h108584
  by_cases h109084 : i < 109084
  · exact icsRange448 i (by omega) h109084
  by_cases h109584 : i < 109584
  · exact icsRange449 i (by omega) h109584
  by_cases h110084 : i < 110084
  · exact icsRange450 i (by omega) h110084
  exact icsRange451 i (by omega) (by omega)

end Ant
