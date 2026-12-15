import LplCerts.ImpCases.Data

/-! Node checks 78452–80701 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange368 : ∀ i, 78452 ≤ i → i < 78940 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 78452 488 = true)

theorem icsRange369 : ∀ i, 78940 ≤ i → i < 79391 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 78940 451 = true)

theorem icsRange370 : ∀ i, 79391 ≤ i → i < 79891 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 79391 500 = true)

theorem icsRange371 : ∀ i, 79891 ≤ i → i < 80391 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 79891 500 = true)

theorem icsRange372 : ∀ i, 80391 ≤ i → i < 80702 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 80391 311 = true)

theorem icsSpan69 : ∀ i, 78452 ≤ i → i < 80702 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h78940 : i < 78940
  · exact icsRange368 i (by omega) h78940
  by_cases h79391 : i < 79391
  · exact icsRange369 i (by omega) h79391
  by_cases h79891 : i < 79891
  · exact icsRange370 i (by omega) h79891
  by_cases h80391 : i < 80391
  · exact icsRange371 i (by omega) h80391
  exact icsRange372 i (by omega) (by omega)

end Ant
