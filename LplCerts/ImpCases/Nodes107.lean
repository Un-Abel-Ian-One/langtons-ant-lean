import LplCerts.ImpCases.Data

/-! Node checks 182609–187608 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange627 : ∀ i, 182609 ≤ i → i < 183109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 182609 500 = true)

theorem icsRange628 : ∀ i, 183109 ≤ i → i < 183609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 183109 500 = true)

theorem icsRange629 : ∀ i, 183609 ≤ i → i < 184109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 183609 500 = true)

theorem icsRange630 : ∀ i, 184109 ≤ i → i < 184609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 184109 500 = true)

theorem icsRange631 : ∀ i, 184609 ≤ i → i < 185109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 184609 500 = true)

theorem icsRange632 : ∀ i, 185109 ≤ i → i < 185609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 185109 500 = true)

theorem icsRange633 : ∀ i, 185609 ≤ i → i < 186109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 185609 500 = true)

theorem icsRange634 : ∀ i, 186109 ≤ i → i < 186609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 186109 500 = true)

theorem icsRange635 : ∀ i, 186609 ≤ i → i < 187109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 186609 500 = true)

theorem icsRange636 : ∀ i, 187109 ≤ i → i < 187609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 187109 500 = true)

theorem icsSpan107 : ∀ i, 182609 ≤ i → i < 187609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h183109 : i < 183109
  · exact icsRange627 i (by omega) h183109
  by_cases h183609 : i < 183609
  · exact icsRange628 i (by omega) h183609
  by_cases h184109 : i < 184109
  · exact icsRange629 i (by omega) h184109
  by_cases h184609 : i < 184609
  · exact icsRange630 i (by omega) h184609
  by_cases h185109 : i < 185109
  · exact icsRange631 i (by omega) h185109
  by_cases h185609 : i < 185609
  · exact icsRange632 i (by omega) h185609
  by_cases h186109 : i < 186109
  · exact icsRange633 i (by omega) h186109
  by_cases h186609 : i < 186609
  · exact icsRange634 i (by omega) h186609
  by_cases h187109 : i < 187109
  · exact icsRange635 i (by omega) h187109
  exact icsRange636 i (by omega) (by omega)

end Ant
