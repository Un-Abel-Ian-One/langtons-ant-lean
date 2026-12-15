import LplCerts.ImpCases.Data

/-! Node checks 261226–264725 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange803 : ∀ i, 261226 ≤ i → i < 261726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 261226 500 = true)

theorem icsRange804 : ∀ i, 261726 ≤ i → i < 262226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 261726 500 = true)

theorem icsRange805 : ∀ i, 262226 ≤ i → i < 262726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 262226 500 = true)

theorem icsRange806 : ∀ i, 262726 ≤ i → i < 263226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 262726 500 = true)

theorem icsRange807 : ∀ i, 263226 ≤ i → i < 263726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 263226 500 = true)

theorem icsRange808 : ∀ i, 263726 ≤ i → i < 264226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 263726 500 = true)

theorem icsRange809 : ∀ i, 264226 ≤ i → i < 264726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 264226 500 = true)

theorem icsSpan130 : ∀ i, 261226 ≤ i → i < 264726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h261726 : i < 261726
  · exact icsRange803 i (by omega) h261726
  by_cases h262226 : i < 262226
  · exact icsRange804 i (by omega) h262226
  by_cases h262726 : i < 262726
  · exact icsRange805 i (by omega) h262726
  by_cases h263226 : i < 263226
  · exact icsRange806 i (by omega) h263226
  by_cases h263726 : i < 263726
  · exact icsRange807 i (by omega) h263726
  by_cases h264226 : i < 264226
  · exact icsRange808 i (by omega) h264226
  exact icsRange809 i (by omega) (by omega)

end Ant
