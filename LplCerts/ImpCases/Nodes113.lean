import LplCerts.ImpCases.Data

/-! Node checks 205434–207418 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange676 : ∀ i, 205434 ≤ i → i < 205934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 205434 500 = true)

theorem icsRange677 : ∀ i, 205934 ≤ i → i < 206434 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 205934 500 = true)

theorem icsRange678 : ∀ i, 206434 ≤ i → i < 206934 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 206434 500 = true)

theorem icsRange679 : ∀ i, 206934 ≤ i → i < 207205 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 206934 271 = true)

theorem icsRange680 : ∀ i, 207205 ≤ i → i < 207419 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 207205 214 = true)

theorem icsSpan113 : ∀ i, 205434 ≤ i → i < 207419 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h205934 : i < 205934
  · exact icsRange676 i (by omega) h205934
  by_cases h206434 : i < 206434
  · exact icsRange677 i (by omega) h206434
  by_cases h206934 : i < 206934
  · exact icsRange678 i (by omega) h206934
  by_cases h207205 : i < 207205
  · exact icsRange679 i (by omega) h207205
  exact icsRange680 i (by omega) (by omega)

end Ant
