import LplCerts.ImpCases.Data

/-! Node checks 222312–225842 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange717 : ∀ i, 222312 ≤ i → i < 222343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 222312 31 = true)

theorem icsRange718 : ∀ i, 222343 ≤ i → i < 222843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 222343 500 = true)

theorem icsRange719 : ∀ i, 222843 ≤ i → i < 223343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 222843 500 = true)

theorem icsRange720 : ∀ i, 223343 ≤ i → i < 223843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 223343 500 = true)

theorem icsRange721 : ∀ i, 223843 ≤ i → i < 224343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 223843 500 = true)

theorem icsRange722 : ∀ i, 224343 ≤ i → i < 224843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 224343 500 = true)

theorem icsRange723 : ∀ i, 224843 ≤ i → i < 225343 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 224843 500 = true)

theorem icsRange724 : ∀ i, 225343 ≤ i → i < 225843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 225343 500 = true)

theorem icsSpan119 : ∀ i, 222312 ≤ i → i < 225843 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h222343 : i < 222343
  · exact icsRange717 i (by omega) h222343
  by_cases h222843 : i < 222843
  · exact icsRange718 i (by omega) h222843
  by_cases h223343 : i < 223343
  · exact icsRange719 i (by omega) h223343
  by_cases h223843 : i < 223843
  · exact icsRange720 i (by omega) h223843
  by_cases h224343 : i < 224343
  · exact icsRange721 i (by omega) h224343
  by_cases h224843 : i < 224843
  · exact icsRange722 i (by omega) h224843
  by_cases h225343 : i < 225343
  · exact icsRange723 i (by omega) h225343
  exact icsRange724 i (by omega) (by omega)

end Ant
