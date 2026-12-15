import LplCerts.ImpCases.Data

/-! Node checks 526446–530445 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1362 : ∀ i, 526446 ≤ i → i < 526946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 526446 500 = true)

theorem icsRange1363 : ∀ i, 526946 ≤ i → i < 527446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 526946 500 = true)

theorem icsRange1364 : ∀ i, 527446 ≤ i → i < 527946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 527446 500 = true)

theorem icsRange1365 : ∀ i, 527946 ≤ i → i < 528446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 527946 500 = true)

theorem icsRange1366 : ∀ i, 528446 ≤ i → i < 528946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 528446 500 = true)

theorem icsRange1367 : ∀ i, 528946 ≤ i → i < 529446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 528946 500 = true)

theorem icsRange1368 : ∀ i, 529446 ≤ i → i < 529946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 529446 500 = true)

theorem icsRange1369 : ∀ i, 529946 ≤ i → i < 530446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 529946 500 = true)

theorem icsSpan197 : ∀ i, 526446 ≤ i → i < 530446 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h526946 : i < 526946
  · exact icsRange1362 i (by omega) h526946
  by_cases h527446 : i < 527446
  · exact icsRange1363 i (by omega) h527446
  by_cases h527946 : i < 527946
  · exact icsRange1364 i (by omega) h527946
  by_cases h528446 : i < 528446
  · exact icsRange1365 i (by omega) h528446
  by_cases h528946 : i < 528946
  · exact icsRange1366 i (by omega) h528946
  by_cases h529446 : i < 529446
  · exact icsRange1367 i (by omega) h529446
  by_cases h529946 : i < 529946
  · exact icsRange1368 i (by omega) h529946
  exact icsRange1369 i (by omega) (by omega)

end Ant
