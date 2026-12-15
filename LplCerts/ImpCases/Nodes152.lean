import LplCerts.ImpCases.Data

/-! Node checks 339234–345233 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange974 : ∀ i, 339234 ≤ i → i < 339734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 339234 500 = true)

theorem icsRange975 : ∀ i, 339734 ≤ i → i < 340234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 339734 500 = true)

theorem icsRange976 : ∀ i, 340234 ≤ i → i < 340734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 340234 500 = true)

theorem icsRange977 : ∀ i, 340734 ≤ i → i < 341234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 340734 500 = true)

theorem icsRange978 : ∀ i, 341234 ≤ i → i < 341734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 341234 500 = true)

theorem icsRange979 : ∀ i, 341734 ≤ i → i < 342234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 341734 500 = true)

theorem icsRange980 : ∀ i, 342234 ≤ i → i < 342734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 342234 500 = true)

theorem icsRange981 : ∀ i, 342734 ≤ i → i < 343234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 342734 500 = true)

theorem icsRange982 : ∀ i, 343234 ≤ i → i < 343734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 343234 500 = true)

theorem icsRange983 : ∀ i, 343734 ≤ i → i < 344234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 343734 500 = true)

theorem icsRange984 : ∀ i, 344234 ≤ i → i < 344734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 344234 500 = true)

theorem icsRange985 : ∀ i, 344734 ≤ i → i < 345234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 344734 500 = true)

theorem icsSpan152 : ∀ i, 339234 ≤ i → i < 345234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h339734 : i < 339734
  · exact icsRange974 i (by omega) h339734
  by_cases h340234 : i < 340234
  · exact icsRange975 i (by omega) h340234
  by_cases h340734 : i < 340734
  · exact icsRange976 i (by omega) h340734
  by_cases h341234 : i < 341234
  · exact icsRange977 i (by omega) h341234
  by_cases h341734 : i < 341734
  · exact icsRange978 i (by omega) h341734
  by_cases h342234 : i < 342234
  · exact icsRange979 i (by omega) h342234
  by_cases h342734 : i < 342734
  · exact icsRange980 i (by omega) h342734
  by_cases h343234 : i < 343234
  · exact icsRange981 i (by omega) h343234
  by_cases h343734 : i < 343734
  · exact icsRange982 i (by omega) h343734
  by_cases h344234 : i < 344234
  · exact icsRange983 i (by omega) h344234
  by_cases h344734 : i < 344734
  · exact icsRange984 i (by omega) h344734
  exact icsRange985 i (by omega) (by omega)

end Ant
