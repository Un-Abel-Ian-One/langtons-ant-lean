import LplCerts.ImpCases.Data

/-! Node checks 367214–368874 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1033 : ∀ i, 367214 ≤ i → i < 367615 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 367214 401 = true)

theorem icsRange1034 : ∀ i, 367615 ≤ i → i < 368115 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 367615 500 = true)

theorem icsRange1035 : ∀ i, 368115 ≤ i → i < 368305 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 368115 190 = true)

theorem icsRange1036 : ∀ i, 368305 ≤ i → i < 368344 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 368305 39 = true)

theorem icsRange1037 : ∀ i, 368344 ≤ i → i < 368375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 368344 31 = true)

theorem icsRange1038 : ∀ i, 368375 ≤ i → i < 368875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 368375 500 = true)

theorem icsSpan159 : ∀ i, 367214 ≤ i → i < 368875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h367615 : i < 367615
  · exact icsRange1033 i (by omega) h367615
  by_cases h368115 : i < 368115
  · exact icsRange1034 i (by omega) h368115
  by_cases h368305 : i < 368305
  · exact icsRange1035 i (by omega) h368305
  by_cases h368344 : i < 368344
  · exact icsRange1036 i (by omega) h368344
  by_cases h368375 : i < 368375
  · exact icsRange1037 i (by omega) h368375
  exact icsRange1038 i (by omega) (by omega)

end Ant
