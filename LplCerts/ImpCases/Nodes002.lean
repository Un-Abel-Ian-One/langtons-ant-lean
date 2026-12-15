import LplCerts.ImpCases.Data

/-! Node checks 246–420 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange10 : ∀ i, 246 ≤ i → i < 281 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 246 35 = true)

theorem icsRange11 : ∀ i, 281 ≤ i → i < 348 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 281 67 = true)

theorem icsRange12 : ∀ i, 348 ≤ i → i < 376 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 348 28 = true)

theorem icsRange13 : ∀ i, 376 ≤ i → i < 398 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 376 22 = true)

theorem icsRange14 : ∀ i, 398 ≤ i → i < 421 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 398 23 = true)

theorem icsSpan2 : ∀ i, 246 ≤ i → i < 421 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h281 : i < 281
  · exact icsRange10 i (by omega) h281
  by_cases h348 : i < 348
  · exact icsRange11 i (by omega) h348
  by_cases h376 : i < 376
  · exact icsRange12 i (by omega) h376
  by_cases h398 : i < 398
  · exact icsRange13 i (by omega) h398
  exact icsRange14 i (by omega) (by omega)

end Ant
