import LplCerts.ImpCases.Data

/-! Node checks 353714–359213 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1006 : ∀ i, 353714 ≤ i → i < 354214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 353714 500 = true)

theorem icsRange1007 : ∀ i, 354214 ≤ i → i < 354714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 354214 500 = true)

theorem icsRange1008 : ∀ i, 354714 ≤ i → i < 355214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 354714 500 = true)

theorem icsRange1009 : ∀ i, 355214 ≤ i → i < 355714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 355214 500 = true)

theorem icsRange1010 : ∀ i, 355714 ≤ i → i < 356214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 355714 500 = true)

theorem icsRange1011 : ∀ i, 356214 ≤ i → i < 356714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 356214 500 = true)

theorem icsRange1012 : ∀ i, 356714 ≤ i → i < 357214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 356714 500 = true)

theorem icsRange1013 : ∀ i, 357214 ≤ i → i < 357714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 357214 500 = true)

theorem icsRange1014 : ∀ i, 357714 ≤ i → i < 358214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 357714 500 = true)

theorem icsRange1015 : ∀ i, 358214 ≤ i → i < 358714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 358214 500 = true)

theorem icsRange1016 : ∀ i, 358714 ≤ i → i < 359214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 358714 500 = true)

theorem icsSpan156 : ∀ i, 353714 ≤ i → i < 359214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h354214 : i < 354214
  · exact icsRange1006 i (by omega) h354214
  by_cases h354714 : i < 354714
  · exact icsRange1007 i (by omega) h354714
  by_cases h355214 : i < 355214
  · exact icsRange1008 i (by omega) h355214
  by_cases h355714 : i < 355714
  · exact icsRange1009 i (by omega) h355714
  by_cases h356214 : i < 356214
  · exact icsRange1010 i (by omega) h356214
  by_cases h356714 : i < 356714
  · exact icsRange1011 i (by omega) h356714
  by_cases h357214 : i < 357214
  · exact icsRange1012 i (by omega) h357214
  by_cases h357714 : i < 357714
  · exact icsRange1013 i (by omega) h357714
  by_cases h358214 : i < 358214
  · exact icsRange1014 i (by omega) h358214
  by_cases h358714 : i < 358714
  · exact icsRange1015 i (by omega) h358714
  exact icsRange1016 i (by omega) (by omega)

end Ant
