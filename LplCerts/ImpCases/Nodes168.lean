import LplCerts.ImpCases.Data

/-! Node checks 401556–406055 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1108 : ∀ i, 401556 ≤ i → i < 402056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 401556 500 = true)

theorem icsRange1109 : ∀ i, 402056 ≤ i → i < 402556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 402056 500 = true)

theorem icsRange1110 : ∀ i, 402556 ≤ i → i < 403056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 402556 500 = true)

theorem icsRange1111 : ∀ i, 403056 ≤ i → i < 403556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 403056 500 = true)

theorem icsRange1112 : ∀ i, 403556 ≤ i → i < 404056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 403556 500 = true)

theorem icsRange1113 : ∀ i, 404056 ≤ i → i < 404556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 404056 500 = true)

theorem icsRange1114 : ∀ i, 404556 ≤ i → i < 405056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 404556 500 = true)

theorem icsRange1115 : ∀ i, 405056 ≤ i → i < 405556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 405056 500 = true)

theorem icsRange1116 : ∀ i, 405556 ≤ i → i < 406056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 405556 500 = true)

theorem icsSpan168 : ∀ i, 401556 ≤ i → i < 406056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h402056 : i < 402056
  · exact icsRange1108 i (by omega) h402056
  by_cases h402556 : i < 402556
  · exact icsRange1109 i (by omega) h402556
  by_cases h403056 : i < 403056
  · exact icsRange1110 i (by omega) h403056
  by_cases h403556 : i < 403556
  · exact icsRange1111 i (by omega) h403556
  by_cases h404056 : i < 404056
  · exact icsRange1112 i (by omega) h404056
  by_cases h404556 : i < 404556
  · exact icsRange1113 i (by omega) h404556
  by_cases h405056 : i < 405056
  · exact icsRange1114 i (by omega) h405056
  by_cases h405556 : i < 405556
  · exact icsRange1115 i (by omega) h405556
  exact icsRange1116 i (by omega) (by omega)

end Ant
