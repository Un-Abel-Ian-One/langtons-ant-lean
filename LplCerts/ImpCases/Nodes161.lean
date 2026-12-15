import LplCerts.ImpCases.Data

/-! Node checks 375375–379874 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1052 : ∀ i, 375375 ≤ i → i < 375875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 375375 500 = true)

theorem icsRange1053 : ∀ i, 375875 ≤ i → i < 376375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 375875 500 = true)

theorem icsRange1054 : ∀ i, 376375 ≤ i → i < 376875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 376375 500 = true)

theorem icsRange1055 : ∀ i, 376875 ≤ i → i < 377375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 376875 500 = true)

theorem icsRange1056 : ∀ i, 377375 ≤ i → i < 377875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 377375 500 = true)

theorem icsRange1057 : ∀ i, 377875 ≤ i → i < 378375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 377875 500 = true)

theorem icsRange1058 : ∀ i, 378375 ≤ i → i < 378875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 378375 500 = true)

theorem icsRange1059 : ∀ i, 378875 ≤ i → i < 379375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 378875 500 = true)

theorem icsRange1060 : ∀ i, 379375 ≤ i → i < 379875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 379375 500 = true)

theorem icsSpan161 : ∀ i, 375375 ≤ i → i < 379875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h375875 : i < 375875
  · exact icsRange1052 i (by omega) h375875
  by_cases h376375 : i < 376375
  · exact icsRange1053 i (by omega) h376375
  by_cases h376875 : i < 376875
  · exact icsRange1054 i (by omega) h376875
  by_cases h377375 : i < 377375
  · exact icsRange1055 i (by omega) h377375
  by_cases h377875 : i < 377875
  · exact icsRange1056 i (by omega) h377875
  by_cases h378375 : i < 378375
  · exact icsRange1057 i (by omega) h378375
  by_cases h378875 : i < 378875
  · exact icsRange1058 i (by omega) h378875
  by_cases h379375 : i < 379375
  · exact icsRange1059 i (by omega) h379375
  exact icsRange1060 i (by omega) (by omega)

end Ant
