import LplCerts.ImpCases.Data

/-! Node checks 39839–43215 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange254 : ∀ i, 39839 ≤ i → i < 40339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39839 500 = true)

theorem icsRange255 : ∀ i, 40339 ≤ i → i < 40839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 40339 500 = true)

theorem icsRange256 : ∀ i, 40839 ≤ i → i < 41339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 40839 500 = true)

theorem icsRange257 : ∀ i, 41339 ≤ i → i < 41839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 41339 500 = true)

theorem icsRange258 : ∀ i, 41839 ≤ i → i < 42339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 41839 500 = true)

theorem icsRange259 : ∀ i, 42339 ≤ i → i < 42839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 42339 500 = true)

theorem icsRange260 : ∀ i, 42839 ≤ i → i < 43216 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 42839 377 = true)

theorem icsSpan50 : ∀ i, 39839 ≤ i → i < 43216 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h40339 : i < 40339
  · exact icsRange254 i (by omega) h40339
  by_cases h40839 : i < 40839
  · exact icsRange255 i (by omega) h40839
  by_cases h41339 : i < 41339
  · exact icsRange256 i (by omega) h41339
  by_cases h41839 : i < 41839
  · exact icsRange257 i (by omega) h41839
  by_cases h42339 : i < 42339
  · exact icsRange258 i (by omega) h42339
  by_cases h42839 : i < 42839
  · exact icsRange259 i (by omega) h42839
  exact icsRange260 i (by omega) (by omega)

end Ant
