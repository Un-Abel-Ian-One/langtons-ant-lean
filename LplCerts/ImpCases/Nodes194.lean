import LplCerts.ImpCases.Data

/-! Node checks 513725–517224 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1336 : ∀ i, 513725 ≤ i → i < 514225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 513725 500 = true)

theorem icsRange1337 : ∀ i, 514225 ≤ i → i < 514725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 514225 500 = true)

theorem icsRange1338 : ∀ i, 514725 ≤ i → i < 515225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 514725 500 = true)

theorem icsRange1339 : ∀ i, 515225 ≤ i → i < 515725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 515225 500 = true)

theorem icsRange1340 : ∀ i, 515725 ≤ i → i < 516225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 515725 500 = true)

theorem icsRange1341 : ∀ i, 516225 ≤ i → i < 516725 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 516225 500 = true)

theorem icsRange1342 : ∀ i, 516725 ≤ i → i < 517225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 516725 500 = true)

theorem icsSpan194 : ∀ i, 513725 ≤ i → i < 517225 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h514225 : i < 514225
  · exact icsRange1336 i (by omega) h514225
  by_cases h514725 : i < 514725
  · exact icsRange1337 i (by omega) h514725
  by_cases h515225 : i < 515225
  · exact icsRange1338 i (by omega) h515225
  by_cases h515725 : i < 515725
  · exact icsRange1339 i (by omega) h515725
  by_cases h516225 : i < 516225
  · exact icsRange1340 i (by omega) h516225
  by_cases h516725 : i < 516725
  · exact icsRange1341 i (by omega) h516725
  exact icsRange1342 i (by omega) (by omega)

end Ant
