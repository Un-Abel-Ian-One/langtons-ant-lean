import LplCerts.ImpCases.Data

/-! Node checks 280515–285253 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange846 : ∀ i, 280515 ≤ i → i < 280754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 280515 239 = true)

theorem icsRange847 : ∀ i, 280754 ≤ i → i < 281254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 280754 500 = true)

theorem icsRange848 : ∀ i, 281254 ≤ i → i < 281754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 281254 500 = true)

theorem icsRange849 : ∀ i, 281754 ≤ i → i < 282254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 281754 500 = true)

theorem icsRange850 : ∀ i, 282254 ≤ i → i < 282754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 282254 500 = true)

theorem icsRange851 : ∀ i, 282754 ≤ i → i < 283254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 282754 500 = true)

theorem icsRange852 : ∀ i, 283254 ≤ i → i < 283754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 283254 500 = true)

theorem icsRange853 : ∀ i, 283754 ≤ i → i < 284254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 283754 500 = true)

theorem icsRange854 : ∀ i, 284254 ≤ i → i < 284754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 284254 500 = true)

theorem icsRange855 : ∀ i, 284754 ≤ i → i < 285254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 284754 500 = true)

theorem icsSpan136 : ∀ i, 280515 ≤ i → i < 285254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h280754 : i < 280754
  · exact icsRange846 i (by omega) h280754
  by_cases h281254 : i < 281254
  · exact icsRange847 i (by omega) h281254
  by_cases h281754 : i < 281754
  · exact icsRange848 i (by omega) h281754
  by_cases h282254 : i < 282254
  · exact icsRange849 i (by omega) h282254
  by_cases h282754 : i < 282754
  · exact icsRange850 i (by omega) h282754
  by_cases h283254 : i < 283254
  · exact icsRange851 i (by omega) h283254
  by_cases h283754 : i < 283754
  · exact icsRange852 i (by omega) h283754
  by_cases h284254 : i < 284254
  · exact icsRange853 i (by omega) h284254
  by_cases h284754 : i < 284754
  · exact icsRange854 i (by omega) h284754
  exact icsRange855 i (by omega) (by omega)

end Ant
