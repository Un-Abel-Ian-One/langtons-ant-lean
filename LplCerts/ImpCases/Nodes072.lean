import LplCerts.ImpCases.Data

/-! Node checks 83968–88467 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange385 : ∀ i, 83968 ≤ i → i < 84468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 83968 500 = true)

theorem icsRange386 : ∀ i, 84468 ≤ i → i < 84968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 84468 500 = true)

theorem icsRange387 : ∀ i, 84968 ≤ i → i < 85468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 84968 500 = true)

theorem icsRange388 : ∀ i, 85468 ≤ i → i < 85968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 85468 500 = true)

theorem icsRange389 : ∀ i, 85968 ≤ i → i < 86468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 85968 500 = true)

theorem icsRange390 : ∀ i, 86468 ≤ i → i < 86968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 86468 500 = true)

theorem icsRange391 : ∀ i, 86968 ≤ i → i < 87468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 86968 500 = true)

theorem icsRange392 : ∀ i, 87468 ≤ i → i < 87968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 87468 500 = true)

theorem icsRange393 : ∀ i, 87968 ≤ i → i < 88468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 87968 500 = true)

theorem icsSpan72 : ∀ i, 83968 ≤ i → i < 88468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h84468 : i < 84468
  · exact icsRange385 i (by omega) h84468
  by_cases h84968 : i < 84968
  · exact icsRange386 i (by omega) h84968
  by_cases h85468 : i < 85468
  · exact icsRange387 i (by omega) h85468
  by_cases h85968 : i < 85968
  · exact icsRange388 i (by omega) h85968
  by_cases h86468 : i < 86468
  · exact icsRange389 i (by omega) h86468
  by_cases h86968 : i < 86968
  · exact icsRange390 i (by omega) h86968
  by_cases h87468 : i < 87468
  · exact icsRange391 i (by omega) h87468
  by_cases h87968 : i < 87968
  · exact icsRange392 i (by omega) h87968
  exact icsRange393 i (by omega) (by omega)

end Ant
