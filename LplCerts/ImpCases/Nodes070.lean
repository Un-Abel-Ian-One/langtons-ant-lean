import LplCerts.ImpCases.Data

/-! Node checks 80702–81887 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange373 : ∀ i, 80702 ≤ i → i < 81121 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 80702 419 = true)

theorem icsRange374 : ∀ i, 81121 ≤ i → i < 81333 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81121 212 = true)

theorem icsRange375 : ∀ i, 81333 ≤ i → i < 81501 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81333 168 = true)

theorem icsRange376 : ∀ i, 81501 ≤ i → i < 81724 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81501 223 = true)

theorem icsRange377 : ∀ i, 81724 ≤ i → i < 81888 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 81724 164 = true)

theorem icsSpan70 : ∀ i, 80702 ≤ i → i < 81888 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h81121 : i < 81121
  · exact icsRange373 i (by omega) h81121
  by_cases h81333 : i < 81333
  · exact icsRange374 i (by omega) h81333
  by_cases h81501 : i < 81501
  · exact icsRange375 i (by omega) h81501
  by_cases h81724 : i < 81724
  · exact icsRange376 i (by omega) h81724
  exact icsRange377 i (by omega) (by omega)

end Ant
