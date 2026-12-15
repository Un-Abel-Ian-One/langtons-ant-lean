import LplCerts.ImpCases.Data

/-! Node checks 897760–901259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2117 : ∀ i, 897760 ≤ i → i < 898260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 897760 500 = true)

theorem icsRange2118 : ∀ i, 898260 ≤ i → i < 898760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 898260 500 = true)

theorem icsRange2119 : ∀ i, 898760 ≤ i → i < 899260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 898760 500 = true)

theorem icsRange2120 : ∀ i, 899260 ≤ i → i < 899760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 899260 500 = true)

theorem icsRange2121 : ∀ i, 899760 ≤ i → i < 900260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 899760 500 = true)

theorem icsRange2122 : ∀ i, 900260 ≤ i → i < 900760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 900260 500 = true)

theorem icsRange2123 : ∀ i, 900760 ≤ i → i < 901260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 900760 500 = true)

theorem icsSpan288 : ∀ i, 897760 ≤ i → i < 901260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h898260 : i < 898260
  · exact icsRange2117 i (by omega) h898260
  by_cases h898760 : i < 898760
  · exact icsRange2118 i (by omega) h898760
  by_cases h899260 : i < 899260
  · exact icsRange2119 i (by omega) h899260
  by_cases h899760 : i < 899760
  · exact icsRange2120 i (by omega) h899760
  by_cases h900260 : i < 900260
  · exact icsRange2121 i (by omega) h900260
  by_cases h900760 : i < 900760
  · exact icsRange2122 i (by omega) h900760
  exact icsRange2123 i (by omega) (by omega)

end Ant
