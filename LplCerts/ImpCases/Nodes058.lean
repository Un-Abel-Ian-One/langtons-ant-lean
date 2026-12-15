import LplCerts.ImpCases.Data

/-! Node checks 54489–55616 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange300 : ∀ i, 54489 ≤ i → i < 54551 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54489 62 = true)

theorem icsRange301 : ∀ i, 54551 ≤ i → i < 54563 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54551 12 = true)

theorem icsRange302 : ∀ i, 54563 ≤ i → i < 54603 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54563 40 = true)

theorem icsRange303 : ∀ i, 54603 ≤ i → i < 54617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54603 14 = true)

theorem icsRange304 : ∀ i, 54617 ≤ i → i < 55117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 54617 500 = true)

theorem icsRange305 : ∀ i, 55117 ≤ i → i < 55617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 55117 500 = true)

theorem icsSpan58 : ∀ i, 54489 ≤ i → i < 55617 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h54551 : i < 54551
  · exact icsRange300 i (by omega) h54551
  by_cases h54563 : i < 54563
  · exact icsRange301 i (by omega) h54563
  by_cases h54603 : i < 54603
  · exact icsRange302 i (by omega) h54603
  by_cases h54617 : i < 54617
  · exact icsRange303 i (by omega) h54617
  by_cases h55117 : i < 55117
  · exact icsRange304 i (by omega) h55117
  exact icsRange305 i (by omega) (by omega)

end Ant
