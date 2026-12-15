import LplCerts.ImpCases.Data

/-! Node checks 187609–191108 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange637 : ∀ i, 187609 ≤ i → i < 188109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 187609 500 = true)

theorem icsRange638 : ∀ i, 188109 ≤ i → i < 188609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 188109 500 = true)

theorem icsRange639 : ∀ i, 188609 ≤ i → i < 189109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 188609 500 = true)

theorem icsRange640 : ∀ i, 189109 ≤ i → i < 189609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 189109 500 = true)

theorem icsRange641 : ∀ i, 189609 ≤ i → i < 190109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 189609 500 = true)

theorem icsRange642 : ∀ i, 190109 ≤ i → i < 190609 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 190109 500 = true)

theorem icsRange643 : ∀ i, 190609 ≤ i → i < 191109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 190609 500 = true)

theorem icsSpan108 : ∀ i, 187609 ≤ i → i < 191109 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h188109 : i < 188109
  · exact icsRange637 i (by omega) h188109
  by_cases h188609 : i < 188609
  · exact icsRange638 i (by omega) h188609
  by_cases h189109 : i < 189109
  · exact icsRange639 i (by omega) h189109
  by_cases h189609 : i < 189609
  · exact icsRange640 i (by omega) h189609
  by_cases h190109 : i < 190109
  · exact icsRange641 i (by omega) h190109
  by_cases h190609 : i < 190609
  · exact icsRange642 i (by omega) h190609
  exact icsRange643 i (by omega) (by omega)

end Ant
