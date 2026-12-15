import LplCerts.ImpCases.Data

/-! Node checks 126555–127313 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange490 : ∀ i, 126555 ≤ i → i < 126740 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 126555 185 = true)

theorem icsRange491 : ∀ i, 126740 ≤ i → i < 127108 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 126740 368 = true)

theorem icsRange492 : ∀ i, 127108 ≤ i → i < 127200 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127108 92 = true)

theorem icsRange493 : ∀ i, 127200 ≤ i → i < 127236 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127200 36 = true)

theorem icsRange494 : ∀ i, 127236 ≤ i → i < 127314 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 127236 78 = true)

theorem icsSpan88 : ∀ i, 126555 ≤ i → i < 127314 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h126740 : i < 126740
  · exact icsRange490 i (by omega) h126740
  by_cases h127108 : i < 127108
  · exact icsRange491 i (by omega) h127108
  by_cases h127200 : i < 127200
  · exact icsRange492 i (by omega) h127200
  by_cases h127236 : i < 127236
  · exact icsRange493 i (by omega) h127236
  exact icsRange494 i (by omega) (by omega)

end Ant
