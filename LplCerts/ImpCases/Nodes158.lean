import LplCerts.ImpCases.Data

/-! Node checks 363714–367213 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1026 : ∀ i, 363714 ≤ i → i < 364214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 363714 500 = true)

theorem icsRange1027 : ∀ i, 364214 ≤ i → i < 364714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 364214 500 = true)

theorem icsRange1028 : ∀ i, 364714 ≤ i → i < 365214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 364714 500 = true)

theorem icsRange1029 : ∀ i, 365214 ≤ i → i < 365714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 365214 500 = true)

theorem icsRange1030 : ∀ i, 365714 ≤ i → i < 366214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 365714 500 = true)

theorem icsRange1031 : ∀ i, 366214 ≤ i → i < 366714 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 366214 500 = true)

theorem icsRange1032 : ∀ i, 366714 ≤ i → i < 367214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 366714 500 = true)

theorem icsSpan158 : ∀ i, 363714 ≤ i → i < 367214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h364214 : i < 364214
  · exact icsRange1026 i (by omega) h364214
  by_cases h364714 : i < 364714
  · exact icsRange1027 i (by omega) h364714
  by_cases h365214 : i < 365214
  · exact icsRange1028 i (by omega) h365214
  by_cases h365714 : i < 365714
  · exact icsRange1029 i (by omega) h365714
  by_cases h366214 : i < 366214
  · exact icsRange1030 i (by omega) h366214
  by_cases h366714 : i < 366714
  · exact icsRange1031 i (by omega) h366714
  exact icsRange1032 i (by omega) (by omega)

end Ant
