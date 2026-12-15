import LplCerts.ImpCases.Data

/-! Node checks 299003–304002 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange887 : ∀ i, 299003 ≤ i → i < 299503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 299003 500 = true)

theorem icsRange888 : ∀ i, 299503 ≤ i → i < 300003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 299503 500 = true)

theorem icsRange889 : ∀ i, 300003 ≤ i → i < 300503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 300003 500 = true)

theorem icsRange890 : ∀ i, 300503 ≤ i → i < 301003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 300503 500 = true)

theorem icsRange891 : ∀ i, 301003 ≤ i → i < 301503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 301003 500 = true)

theorem icsRange892 : ∀ i, 301503 ≤ i → i < 302003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 301503 500 = true)

theorem icsRange893 : ∀ i, 302003 ≤ i → i < 302503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 302003 500 = true)

theorem icsRange894 : ∀ i, 302503 ≤ i → i < 303003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 302503 500 = true)

theorem icsRange895 : ∀ i, 303003 ≤ i → i < 303503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 303003 500 = true)

theorem icsRange896 : ∀ i, 303503 ≤ i → i < 304003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 303503 500 = true)

theorem icsSpan141 : ∀ i, 299003 ≤ i → i < 304003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h299503 : i < 299503
  · exact icsRange887 i (by omega) h299503
  by_cases h300003 : i < 300003
  · exact icsRange888 i (by omega) h300003
  by_cases h300503 : i < 300503
  · exact icsRange889 i (by omega) h300503
  by_cases h301003 : i < 301003
  · exact icsRange890 i (by omega) h301003
  by_cases h301503 : i < 301503
  · exact icsRange891 i (by omega) h301503
  by_cases h302003 : i < 302003
  · exact icsRange892 i (by omega) h302003
  by_cases h302503 : i < 302503
  · exact icsRange893 i (by omega) h302503
  by_cases h303003 : i < 303003
  · exact icsRange894 i (by omega) h303003
  by_cases h303503 : i < 303503
  · exact icsRange895 i (by omega) h303503
  exact icsRange896 i (by omega) (by omega)

end Ant
