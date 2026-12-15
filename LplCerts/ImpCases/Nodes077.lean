import LplCerts.ImpCases.Data

/-! Node checks 97197–100196 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange419 : ∀ i, 97197 ≤ i → i < 97697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 97197 500 = true)

theorem icsRange420 : ∀ i, 97697 ≤ i → i < 98197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 97697 500 = true)

theorem icsRange421 : ∀ i, 98197 ≤ i → i < 98697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 98197 500 = true)

theorem icsRange422 : ∀ i, 98697 ≤ i → i < 99197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 98697 500 = true)

theorem icsRange423 : ∀ i, 99197 ≤ i → i < 99697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 99197 500 = true)

theorem icsRange424 : ∀ i, 99697 ≤ i → i < 100197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 99697 500 = true)

theorem icsSpan77 : ∀ i, 97197 ≤ i → i < 100197 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h97697 : i < 97697
  · exact icsRange419 i (by omega) h97697
  by_cases h98197 : i < 98197
  · exact icsRange420 i (by omega) h98197
  by_cases h98697 : i < 98697
  · exact icsRange421 i (by omega) h98697
  by_cases h99197 : i < 99197
  · exact icsRange422 i (by omega) h99197
  by_cases h99697 : i < 99697
  · exact icsRange423 i (by omega) h99697
  exact icsRange424 i (by omega) (by omega)

end Ant
