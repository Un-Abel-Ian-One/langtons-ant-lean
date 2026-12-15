import LplCerts.ImpCases.Data

/-! Node checks 208191–213690 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange686 : ∀ i, 208191 ≤ i → i < 208691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 208191 500 = true)

theorem icsRange687 : ∀ i, 208691 ≤ i → i < 209191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 208691 500 = true)

theorem icsRange688 : ∀ i, 209191 ≤ i → i < 209691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 209191 500 = true)

theorem icsRange689 : ∀ i, 209691 ≤ i → i < 210191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 209691 500 = true)

theorem icsRange690 : ∀ i, 210191 ≤ i → i < 210691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 210191 500 = true)

theorem icsRange691 : ∀ i, 210691 ≤ i → i < 211191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 210691 500 = true)

theorem icsRange692 : ∀ i, 211191 ≤ i → i < 211691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 211191 500 = true)

theorem icsRange693 : ∀ i, 211691 ≤ i → i < 212191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 211691 500 = true)

theorem icsRange694 : ∀ i, 212191 ≤ i → i < 212691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 212191 500 = true)

theorem icsRange695 : ∀ i, 212691 ≤ i → i < 213191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 212691 500 = true)

theorem icsRange696 : ∀ i, 213191 ≤ i → i < 213691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 213191 500 = true)

theorem icsSpan115 : ∀ i, 208191 ≤ i → i < 213691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h208691 : i < 208691
  · exact icsRange686 i (by omega) h208691
  by_cases h209191 : i < 209191
  · exact icsRange687 i (by omega) h209191
  by_cases h209691 : i < 209691
  · exact icsRange688 i (by omega) h209691
  by_cases h210191 : i < 210191
  · exact icsRange689 i (by omega) h210191
  by_cases h210691 : i < 210691
  · exact icsRange690 i (by omega) h210691
  by_cases h211191 : i < 211191
  · exact icsRange691 i (by omega) h211191
  by_cases h211691 : i < 211691
  · exact icsRange692 i (by omega) h211691
  by_cases h212191 : i < 212191
  · exact icsRange693 i (by omega) h212191
  by_cases h212691 : i < 212691
  · exact icsRange694 i (by omega) h212691
  by_cases h213191 : i < 213191
  · exact icsRange695 i (by omega) h213191
  exact icsRange696 i (by omega) (by omega)

end Ant
