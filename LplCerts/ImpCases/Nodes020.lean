import LplCerts.ImpCases.Data

/-! Node checks 7706–7966 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange100 : ∀ i, 7706 ≤ i → i < 7800 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7706 94 = true)

theorem icsRange101 : ∀ i, 7800 ≤ i → i < 7824 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7800 24 = true)

theorem icsRange102 : ∀ i, 7824 ≤ i → i < 7857 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7824 33 = true)

theorem icsRange103 : ∀ i, 7857 ≤ i → i < 7899 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7857 42 = true)

theorem icsRange104 : ∀ i, 7899 ≤ i → i < 7967 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 7899 68 = true)

theorem icsSpan20 : ∀ i, 7706 ≤ i → i < 7967 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h7800 : i < 7800
  · exact icsRange100 i (by omega) h7800
  by_cases h7824 : i < 7824
  · exact icsRange101 i (by omega) h7824
  by_cases h7857 : i < 7857
  · exact icsRange102 i (by omega) h7857
  by_cases h7899 : i < 7899
  · exact icsRange103 i (by omega) h7899
  exact icsRange104 i (by omega) (by omega)

end Ant
