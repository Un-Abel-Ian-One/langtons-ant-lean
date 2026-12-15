import LplCerts.ImpCases.Data

/-! Node checks 81888–83967 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange378 : ∀ i, 81888 ≤ i → i < 81930 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81888 42 = true)

theorem icsRange379 : ∀ i, 81930 ≤ i → i < 81955 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81930 25 = true)

theorem icsRange380 : ∀ i, 81955 ≤ i → i < 81968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81955 13 = true)

theorem icsRange381 : ∀ i, 81968 ≤ i → i < 82468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81968 500 = true)

theorem icsRange382 : ∀ i, 82468 ≤ i → i < 82968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 82468 500 = true)

theorem icsRange383 : ∀ i, 82968 ≤ i → i < 83468 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 82968 500 = true)

theorem icsRange384 : ∀ i, 83468 ≤ i → i < 83968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 83468 500 = true)

theorem icsSpan71 : ∀ i, 81888 ≤ i → i < 83968 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h81930 : i < 81930
  · exact icsRange378 i (by omega) h81930
  by_cases h81955 : i < 81955
  · exact icsRange379 i (by omega) h81955
  by_cases h81968 : i < 81968
  · exact icsRange380 i (by omega) h81968
  by_cases h82468 : i < 82468
  · exact icsRange381 i (by omega) h82468
  by_cases h82968 : i < 82968
  · exact icsRange382 i (by omega) h82968
  by_cases h83468 : i < 83468
  · exact icsRange383 i (by omega) h83468
  exact icsRange384 i (by omega) (by omega)

end Ant
