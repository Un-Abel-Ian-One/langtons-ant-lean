import LplCerts.ImpCases.Data

/-! Node checks 38865–39465 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange244 : ∀ i, 38865 ≤ i → i < 39105 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38865 240 = true)

theorem icsRange245 : ∀ i, 39105 ≤ i → i < 39271 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39105 166 = true)

theorem icsRange246 : ∀ i, 39271 ≤ i → i < 39386 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39271 115 = true)

theorem icsRange247 : ∀ i, 39386 ≤ i → i < 39453 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39386 67 = true)

theorem icsRange248 : ∀ i, 39453 ≤ i → i < 39466 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 39453 13 = true)

theorem icsSpan48 : ∀ i, 38865 ≤ i → i < 39466 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h39105 : i < 39105
  · exact icsRange244 i (by omega) h39105
  by_cases h39271 : i < 39271
  · exact icsRange245 i (by omega) h39271
  by_cases h39386 : i < 39386
  · exact icsRange246 i (by omega) h39386
  by_cases h39453 : i < 39453
  · exact icsRange247 i (by omega) h39453
  exact icsRange248 i (by omega) (by omega)

end Ant
