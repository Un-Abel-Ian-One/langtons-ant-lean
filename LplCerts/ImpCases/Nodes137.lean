import LplCerts.ImpCases.Data

/-! Node checks 285254–290253 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange856 : ∀ i, 285254 ≤ i → i < 285754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 285254 500 = true)

theorem icsRange857 : ∀ i, 285754 ≤ i → i < 286254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 285754 500 = true)

theorem icsRange858 : ∀ i, 286254 ≤ i → i < 286754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 286254 500 = true)

theorem icsRange859 : ∀ i, 286754 ≤ i → i < 287254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 286754 500 = true)

theorem icsRange860 : ∀ i, 287254 ≤ i → i < 287754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 287254 500 = true)

theorem icsRange861 : ∀ i, 287754 ≤ i → i < 288254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 287754 500 = true)

theorem icsRange862 : ∀ i, 288254 ≤ i → i < 288754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 288254 500 = true)

theorem icsRange863 : ∀ i, 288754 ≤ i → i < 289254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 288754 500 = true)

theorem icsRange864 : ∀ i, 289254 ≤ i → i < 289754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 289254 500 = true)

theorem icsRange865 : ∀ i, 289754 ≤ i → i < 290254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 289754 500 = true)

theorem icsSpan137 : ∀ i, 285254 ≤ i → i < 290254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h285754 : i < 285754
  · exact icsRange856 i (by omega) h285754
  by_cases h286254 : i < 286254
  · exact icsRange857 i (by omega) h286254
  by_cases h286754 : i < 286754
  · exact icsRange858 i (by omega) h286754
  by_cases h287254 : i < 287254
  · exact icsRange859 i (by omega) h287254
  by_cases h287754 : i < 287754
  · exact icsRange860 i (by omega) h287754
  by_cases h288254 : i < 288254
  · exact icsRange861 i (by omega) h288254
  by_cases h288754 : i < 288754
  · exact icsRange862 i (by omega) h288754
  by_cases h289254 : i < 289254
  · exact icsRange863 i (by omega) h289254
  by_cases h289754 : i < 289754
  · exact icsRange864 i (by omega) h289754
  exact icsRange865 i (by omega) (by omega)

end Ant
