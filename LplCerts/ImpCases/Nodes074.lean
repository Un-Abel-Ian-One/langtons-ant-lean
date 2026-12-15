import LplCerts.ImpCases.Data

/-! Node checks 90899–92324 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange399 : ∀ i, 90899 ≤ i → i < 91378 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 90899 479 = true)

theorem icsRange400 : ∀ i, 91378 ≤ i → i < 91575 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 91378 197 = true)

theorem icsRange401 : ∀ i, 91575 ≤ i → i < 91844 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 91575 269 = true)

theorem icsRange402 : ∀ i, 91844 ≤ i → i < 92107 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 91844 263 = true)

theorem icsRange403 : ∀ i, 92107 ≤ i → i < 92325 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 92107 218 = true)

theorem icsSpan74 : ∀ i, 90899 ≤ i → i < 92325 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h91378 : i < 91378
  · exact icsRange399 i (by omega) h91378
  by_cases h91575 : i < 91575
  · exact icsRange400 i (by omega) h91575
  by_cases h91844 : i < 91844
  · exact icsRange401 i (by omega) h91844
  by_cases h92107 : i < 92107
  · exact icsRange402 i (by omega) h92107
  exact icsRange403 i (by omega) (by omega)

end Ant
