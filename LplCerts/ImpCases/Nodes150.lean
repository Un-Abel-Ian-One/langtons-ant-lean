import LplCerts.ImpCases.Data

/-! Node checks 333859–337858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange961 : ∀ i, 333859 ≤ i → i < 334359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 333859 500 = true)

theorem icsRange962 : ∀ i, 334359 ≤ i → i < 334859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 334359 500 = true)

theorem icsRange963 : ∀ i, 334859 ≤ i → i < 335359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 334859 500 = true)

theorem icsRange964 : ∀ i, 335359 ≤ i → i < 335859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 335359 500 = true)

theorem icsRange965 : ∀ i, 335859 ≤ i → i < 336359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 335859 500 = true)

theorem icsRange966 : ∀ i, 336359 ≤ i → i < 336859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 336359 500 = true)

theorem icsRange967 : ∀ i, 336859 ≤ i → i < 337359 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 336859 500 = true)

theorem icsRange968 : ∀ i, 337359 ≤ i → i < 337859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 337359 500 = true)

theorem icsSpan150 : ∀ i, 333859 ≤ i → i < 337859 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h334359 : i < 334359
  · exact icsRange961 i (by omega) h334359
  by_cases h334859 : i < 334859
  · exact icsRange962 i (by omega) h334859
  by_cases h335359 : i < 335359
  · exact icsRange963 i (by omega) h335359
  by_cases h335859 : i < 335859
  · exact icsRange964 i (by omega) h335859
  by_cases h336359 : i < 336359
  · exact icsRange965 i (by omega) h336359
  by_cases h336859 : i < 336859
  · exact icsRange966 i (by omega) h336859
  by_cases h337359 : i < 337359
  · exact icsRange967 i (by omega) h337359
  exact icsRange968 i (by omega) (by omega)

end Ant
