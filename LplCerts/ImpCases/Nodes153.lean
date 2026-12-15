import LplCerts.ImpCases.Data

/-! Node checks 345234–349733 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange986 : ∀ i, 345234 ≤ i → i < 345734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 345234 500 = true)

theorem icsRange987 : ∀ i, 345734 ≤ i → i < 346234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 345734 500 = true)

theorem icsRange988 : ∀ i, 346234 ≤ i → i < 346734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 346234 500 = true)

theorem icsRange989 : ∀ i, 346734 ≤ i → i < 347234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 346734 500 = true)

theorem icsRange990 : ∀ i, 347234 ≤ i → i < 347734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 347234 500 = true)

theorem icsRange991 : ∀ i, 347734 ≤ i → i < 348234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 347734 500 = true)

theorem icsRange992 : ∀ i, 348234 ≤ i → i < 348734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 348234 500 = true)

theorem icsRange993 : ∀ i, 348734 ≤ i → i < 349234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 348734 500 = true)

theorem icsRange994 : ∀ i, 349234 ≤ i → i < 349734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 349234 500 = true)

theorem icsSpan153 : ∀ i, 345234 ≤ i → i < 349734 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h345734 : i < 345734
  · exact icsRange986 i (by omega) h345734
  by_cases h346234 : i < 346234
  · exact icsRange987 i (by omega) h346234
  by_cases h346734 : i < 346734
  · exact icsRange988 i (by omega) h346734
  by_cases h347234 : i < 347234
  · exact icsRange989 i (by omega) h347234
  by_cases h347734 : i < 347734
  · exact icsRange990 i (by omega) h347734
  by_cases h348234 : i < 348234
  · exact icsRange991 i (by omega) h348234
  by_cases h348734 : i < 348734
  · exact icsRange992 i (by omega) h348734
  by_cases h349234 : i < 349234
  · exact icsRange993 i (by omega) h349234
  exact icsRange994 i (by omega) (by omega)

end Ant
