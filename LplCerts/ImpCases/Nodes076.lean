import LplCerts.ImpCases.Data

/-! Node checks 92853–97196 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange409 : ∀ i, 92853 ≤ i → i < 92869 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92853 16 = true)

theorem icsRange410 : ∀ i, 92869 ≤ i → i < 93197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92869 328 = true)

theorem icsRange411 : ∀ i, 93197 ≤ i → i < 93697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 93197 500 = true)

theorem icsRange412 : ∀ i, 93697 ≤ i → i < 94197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 93697 500 = true)

theorem icsRange413 : ∀ i, 94197 ≤ i → i < 94697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 94197 500 = true)

theorem icsRange414 : ∀ i, 94697 ≤ i → i < 95197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 94697 500 = true)

theorem icsRange415 : ∀ i, 95197 ≤ i → i < 95697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 95197 500 = true)

theorem icsRange416 : ∀ i, 95697 ≤ i → i < 96197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 95697 500 = true)

theorem icsRange417 : ∀ i, 96197 ≤ i → i < 96697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 96197 500 = true)

theorem icsRange418 : ∀ i, 96697 ≤ i → i < 97197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 96697 500 = true)

theorem icsSpan76 : ∀ i, 92853 ≤ i → i < 97197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h92869 : i < 92869
  · exact icsRange409 i (by omega) h92869
  by_cases h93197 : i < 93197
  · exact icsRange410 i (by omega) h93197
  by_cases h93697 : i < 93697
  · exact icsRange411 i (by omega) h93697
  by_cases h94197 : i < 94197
  · exact icsRange412 i (by omega) h94197
  by_cases h94697 : i < 94697
  · exact icsRange413 i (by omega) h94697
  by_cases h95197 : i < 95197
  · exact icsRange414 i (by omega) h95197
  by_cases h95697 : i < 95697
  · exact icsRange415 i (by omega) h95697
  by_cases h96197 : i < 96197
  · exact icsRange416 i (by omega) h96197
  by_cases h96697 : i < 96697
  · exact icsRange417 i (by omega) h96697
  exact icsRange418 i (by omega) (by omega)

end Ant
