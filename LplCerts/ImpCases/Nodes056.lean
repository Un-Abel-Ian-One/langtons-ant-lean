import LplCerts.ImpCases.Data

/-! Node checks 52660–53951 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange290 : ∀ i, 52660 ≤ i → i < 52934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 52660 274 = true)

theorem icsRange291 : ∀ i, 52934 ≤ i → i < 53096 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 52934 162 = true)

theorem icsRange292 : ∀ i, 53096 ≤ i → i < 53393 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 53096 297 = true)

theorem icsRange293 : ∀ i, 53393 ≤ i → i < 53695 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 53393 302 = true)

theorem icsRange294 : ∀ i, 53695 ≤ i → i < 53952 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 53695 257 = true)

theorem icsSpan56 : ∀ i, 52660 ≤ i → i < 53952 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h52934 : i < 52934
  · exact icsRange290 i (by omega) h52934
  by_cases h53096 : i < 53096
  · exact icsRange291 i (by omega) h53096
  by_cases h53393 : i < 53393
  · exact icsRange292 i (by omega) h53393
  by_cases h53695 : i < 53695
  · exact icsRange293 i (by omega) h53695
  exact icsRange294 i (by omega) (by omega)

end Ant
